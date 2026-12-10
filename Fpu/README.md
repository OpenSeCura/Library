# Fpu: a generic RISC-V FPU in Guru

**Review status.** This library was thoroughly reviewed by humans, one step at a time: the
theorems a parent needs in order to use it, the design of the implementation, and what is left
unproved or trusted.  Each step ended in a decision (accept, or change and then accept), and
several led to changes in the design and the proofs.

A single-format, format-ignorant FPU with parameters:

- `F`: the own format `(e, f)` (exponent bits, fraction bits); `FmtS` / `FmtD` / `FmtH` / `FmtQ` /
  `FmtB` = binary32 / 64 / 16 / 128, bfloat16.  FP registers are `fmtW F = e + f + 1` bits wide
  (own-format values are stored unboxed).
- `xlen`: the integer register width.
- `wlen`: the width of the narrow integer conversions (`1 <= wlen <= xlen`; RISC-V W / WU use 32).
  The core contains no fixed integer width.
- `narrow`: a static list of NaN-boxed narrow formats (example: `F = FmtS, narrow = [FmtH; FmtB]`).

Packets carry no format.  The operation is a tagged union of families with their options
(`SpecFpu.FpuOpK`), decoded once (`SpecFpu.decodeOp`) into the core's flat record `FpCore.FpOpDK`:

| Family | Options | RISC-V |
|---|---|---|
| `add` | `negB` | FADD / FSUB |
| `mul` | | FMUL |
| `fma` | `negProd`, `negAdd` | FMADD / FMSUB / FNMSUB / FNMADD |
| `div`, `sqrt` | | FDIV, FSQRT |
| `minmax` | `isMax`, `nanProp` | FMIN / FMAX; Zfa FMINM / FMAXM |
| `sgnj` | `mode` (0/1/2) | FSGNJ / FSGNJN / FSGNJX |
| `cmp` | `mode` (eq/lt/le), `quiet` | FEQ / FLT / FLE; Zfa FLTQ / FLEQ |
| `fclass` | | FCLASS |
| `cvtFI`, `cvtIF` | `unsigned`, `wide` (`xlen`-bit integer, else `wlen`-bit) | FCVT.{W,WU,L,LU}.fmt, FCVT.fmt.{W,WU,L,LU} |
| `round` | `nx` | Zfa FROUND / FROUNDNX |
| `cvtN` | `toNarrow`, `nidx` | FCVT with a boxed narrow format (`nidx` indexes `narrow`) |

The D-only Zfa ops (FCVTMOD.W.D, FMVH.X.D, FMVP.D.X) are out of scope.

## Spec and impl

Both are sets of Guru actions over a state tree, not packaged `Mod`s: the parent calls the actions
from its own rules.  They share the architectural state of `FpuArch.v`.

### Spec (`SpecFpu.v`)

State (`fpuArchTree flen`):

- `fpr_0 .. fpr_1f`: 32 registers of `flen` bits.
- `frm` (3 bits), `fflags` (5 bits), `fs` (2 bits, the `mstatus.FS` field).

Methods (always succeed, atomic):

- `fpuExec pkt x`: reads rs1 / rs2 / rs3 and `frm`, computes the result, writes `rd` if it is an f
  result, ORs the flags into `fflags`, sets `fs` to Dirty, and returns the integer result.
- `fpuRead idx` / `fpuWrite idx v`: raw register access; the write sets `fs` to Dirty.
- `frmRead` / `frmWrite`, `fflagsRead` / `fflagsWrite`, `fcsrRead` / `fcsrWrite`: the writes set
  `fs` to Dirty.
- `fsRead` / `fsWrite`.

Rules: none.

### Impl (`ImplFpu.v`)

State (`implTree ls`):

- The same architectural state as the spec.
- `ctl.pend` (32 bits): one bit per f register that is the destination of an operation in flight.
- `ctl.lpend` (32 bits): one bit per f register reserved by a load.
- `ctl.int.stage`: one latched integer-result operation that has not been computed yet
  (destination, operation, rounding mode, its two operands).
- `ctl.int.intq`: the queue of integer results not collected yet, each with its destination register.
  It is a FIFO with `nint` entries (`ShiftFifo.v`): it returns results in issue order, and a result
  can be collected as soon as it is the oldest.
- The state of each functional unit in `ls`.  Every unit's result goes to an f register.  The
  standard list `fpuFUs mul_stages mul_bps` is:

  | Unit | Families | How |
  |---|---|---|
  | FMA pipe (`pipeFU`) | `add`, `mul`, `fma` | `mul_stages` multiplier stages (each does `mul_bps` bits of the shift-and-add multiplication of the significands, so `mul_stages * mul_bps` must be at least `f + 1`), then a register holding the aligned sum; normalisation and rounding happen at write-back |
  | Quick f-result unit (`quickFU`) | `minmax`, `sgnj`, `cvtIF`, `round`, `cvtN` | Computed at enqueue into a 1-entry output FIFO.  The narrow conversions share one converter: narrow to own, each format unpacks its operand and extends it to the own widths by wiring, and the selected one is rebiased by one adder and rounded by one own-format rounder; own to narrow, the operand is unpacked once and each format rounds it to its own width |
  | Divide / square root (`dsFU`) | `div`, `sqrt` | One iterative unit on shared registers; `f + 3` iterations; one operation at a time |

  Each unit contains only the circuits of its own families (the unit cores of `FpCore.v`).
- The families whose result goes to an integer register (`cvtFI`, `cmp`, `fclass`) are not executed
  by a unit, and take two steps so that no arithmetic is on the issue path.  `fpuIssue` latches
  what the operation reads in `ctl.int.stage`.  The rule `intCompRule` then computes the result
  and flags, ORs the flags into `fflags`, and moves the result into `ctl.int.intq`.  The
  float-to-integer conversion uses one right shifter (`fpToIntH` of `ImplFpuUnits.v`), where the
  core's `fpToInt` has a left and a right shifter behind a mux.

An f register is busy if its `pend` or `lpend` bit is set.  Which of rs1 / rs2 / rs3 an operation
reads depends on its family (`usesRs1E` / `usesRs2E` / `usesRs3E` in `SpecFpu.v`); a source it does
not read is not checked; the unit gets that register's value and ignores it.

Methods (each has a ready flag; a call that is not ready changes nothing):

| Method | Ready when | Effect |
|---|---|---|
| `fpuIssue pkt x` : Bool | the sources the operation reads are not busy, and: for an f result, `rd` not busy and the accepting unit has room; for an integer result, `ctl.int.stage` is free | Reads the operands and sets `fs` to Dirty.  F result: enqueues into the unit and sets the `pend` bit of `rd`.  Integer result: latches `{rd, op, rm, a, b}` in `ctl.int.stage` |
| `fpuIntResp` : Option `{rd, xres}` | `ctl.int.intq` has a result at its head | Dequeues it and returns it with its destination register |
| `fpuReserve rd` : Bool | `rd` not busy | Sets the `lpend` bit of `rd`, sets `fs` to Dirty |
| `fpuFill rd v` : Bool | the `lpend` bit of `rd` is set | Writes `rd`, clears that bit |
| `fpuCancel rd` : Bool | the `lpend` bit of `rd` is set | Clears that bit: a reserved load that will not complete (it faulted) is given up; `rd` keeps its value, `fs` stays Dirty |
| `fpuReadT idx` : Option (Bit flen), `fpuWriteT idx v` : Bool | `idx` not busy | The spec's `fpuRead` / `fpuWrite` |
| `fpuFflagsReadT`, `fpuFcsrReadT`, `fpuFflagsWriteT`, `fpuFcsrWriteT` | `pend = 0` and `ctl.int.stage` is empty | The spec's action |
| `fpuFrmRead`, `fpuFrmWrite`, `fpuFsRead`, `fpuFsWrite` | always | The spec's action |

Integer results are returned in issue order, so the parent may write them to its integer register
file as they arrive.  The FPU does not track integer registers: the parent blocks readers of an
integer register whose result it has not collected.  A latched integer-result operation blocks
access to `fflags` / `fcsr` until `intCompRule` has applied its flags (the next cycle, if
`ctl.int.intq` has room).  A computed result not collected yet does not block it.

A packet whose operation tag names no family (the tag has unused values) is never accepted:
`fpuIssue` returns false for it.  The spec's `fpuExec` computes such a packet as an FMA.  A
decoder never produces one.

Rules (`fpuImplRules`, which the parent adds to its rule list):

- One write-back rule per unit (`wbRule`): if the unit's head is a finished result, write `rd`,
  OR the flags into `fflags`, clear the `pend` bit of `rd`, and dequeue.  Results are written back
  out of order across units.
- Each unit's own internal rules: the FMA pipe's stage-advance rules and the rule that moves the
  aligned sum into its register; one step rule for divide / square root.  The quick f-result unit
  has none.

## What is proved

Format condition `FmtOk G`: `2 <= f` and `f + 1 < 2^(e-1)` (`FmtOk_std`: S, D, H, Q, BF16 satisfy
it).  Integer condition: `0 <= xlen` and `xlen + 4 <= 7 * 2^(e-1)`.

- **Units** (`Proof/FmaStagesProof.v`, `Proof/FpuUnitsProof.v`): the two finish steps of the FMA
  pipe compose to the core's finish (`fmaStages_eq`); the staged FMA pipe and the divide /
  square-root unit compute exactly the core's `fmaSpec` / `divSpec` / `sqrtSpec`
  (`Pipe_/Ds_StageValAt_spec`), with controller theorems.  The quick f-result unit calls the core's `quickFSpec` directly.
- **Integer results** (`Proof/ToIntShiftProof.v`): the one-shifter conversion `fpToIntH` computes
  the core's `fpToInt` on every unpacked operand (`fpToIntH_eq`), so what `intCompRule` computes
  from the latch is the core's `toIntSpec` of the issued operation.
- **Narrow conversions** (`Proof/CvtSplitProof.v`, `Proof/FpuFUProof.v`): a conversion is "bring the
  unpacked source to the point just before rounding" followed by "round in the target format"
  (`cvtFF_split`; the unpacked significand is already normalised, so nothing is needed in
  between).  Widening from a format no wider than the target needs no exponent clamp and no
  sticky bit: the wiring-only extension followed by the rebias is the first part
  (`Proof/CvtWidenProof.v`: `cvtPre_widen_unpack`).  The shared converter computes the spec's
  per-format selection (`cvtOut_spec`).
- **Exponent modes** (`Proof/FpCoreRefProof.v`): the biased hardware core and the unbiased reference
  core compute identical results (`fpuComputeRef_equiv`, `cvtFFRef_equiv`), under `FmtOk` and the
  integer condition.
- **Interface contract** (`Proof/FpuContract.v`, stated with Guru's `Interface.v`): the pipelined
  FPU, used only through its methods, behaves as the atomic spec.  `FpuView S a` relates an impl
  state to an abstract state `a`: the spec state with every accepted operation applied
  (`fa_arch`), the integer results not yet collected, each with its destination register, oldest
  first (`fa_int`), and the registers reserved by loads (`fa_resv`).  Each method moves `a` by its
  `*Step` relation (an accepted `fpuIssue pkt x` is the spec's `execSem`; an integer result is
  appended to `fa_int`, and `fpuIntResp` returns its head), a refused call changes nothing, and the
  internal rules do not change `a`.
  `fpu_contract` holds for any spec mode agreeing with the biased core; `fpu_contract_ref` is the
  instance for the standard fus and the reference core, under `FmtOk`, the integer condition,
  every format in `narrow` being no wider than the own format (in exponent and in fraction), and
  `1 <= nint` (with no room in the integer-result queue, a latched integer-result operation
  would never be computed).
  The contract says nothing about when a call is accepted (no liveness).
- **IEEE 754** (`FlocqProof/`): every operation of the reference core (`FpCoreRef.fpuComputeRef`,
  `FpCoreRef.cvtFFRef`) computes exactly the corresponding IEEE 754 operation of Flocq
  (`BinarySingleNaN`), together with the IEEE exception flags (see the table below).

The spec with `bm = false` (the reference core) is the spec of record: clients state their FPU
correctness against it, for formats satisfying `FmtOk`.

All theorems are admit-free; `Print Assumptions` lists only Guru's disabled kernel checks (guard
check bypassed for `evalExpr`, positivity check unset for `Expr` / `FullFormat`).  The theorems in
`FlocqProof/` additionally list the standard axioms behind Rocq's real numbers (used by Flocq):
`ClassicalDedekindReals.sig_not_dec`, `sig_forall_dec`, `functional_extensionality_dep`,
`Classical_Prop.classic`.

### The core against Flocq

Every theorem is generic in the format `(e, f)` with `2 <= f` and `f + 1 < 2^(e-1)`, and states,
for all inputs and rounding modes, both the result bits and the 5 `fflags` bits.  Results are
compared through Flocq's own bit encoding (`Glue.toB` / `Glue.ofB`; a NaN result encodes to the
RISC-V canonical NaN).

| Op | Theorem (file in `FlocqProof/`) | Compared with |
|---|---|---|
| FADD / FSUB | `fadd_flocq_holds`, `fsub_flocq_holds` (`Add.v`) | `Bplus`, `Bminus` |
| FMUL | `fmul_flocq_holds` (`Mul.v`) | `Bmult` |
| FDIV | `fdiv_flocq_holds` (`Div.v`) | `Bdiv` |
| FSQRT | `fsqrt_flocq_ok` (`Sqrt.v`) | `Bsqrt` |
| FMADD / FMSUB / FNMSUB / FNMADD | `ffma_flocq_thm` (`Fma.v`) | `Bfma` with `Bopp` on `a` / `c` |
| FCVT.fmt.{W,WU,L,LU} | `cvtIF_flocq_holds` (`CvtIF.v`) | `binary_normalize` of the integer |
| FROUND / FROUNDNX | `fround_flocq_holds` (`CvtRound.v`) | `Bnearbyint` |
| FCVT.fmt.fmt | `cvtFF_flocq_holds` (`CvtFF.v`) | `binary_normalize` of the source float's mantissa and exponent |
| FCVT.{W,WU,L,LU}.fmt | `cvtFI_flocq_holds` (`CvtFI.v`) | the saturating `xlen` / `wlen`-bit integer of Flocq's integer rounding of `B2R` |
| FEQ / FLT / FLE / FLTQ / FLEQ | `fcmp_flocq` (`Misc.v`) | `Bcompare`, with the RISC-V NV rules |
| FMIN / FMAX / FMINM / FMAXM | `fminmax_flocq` (`Misc.v`) | `Bcompare` (-0 < +0), with the RISC-V NaN rules |
| FSGNJ / FSGNJN / FSGNJX | `fsgnj_bits`, `fsgnj_flocq` (`Misc.v`) | sign bits; `Bsign` / `Bopp` |
| FCLASS | `fclass_flocq` (`Misc.v`) | the class mask of `toB` |
| FLI (table) | `fli_flocq` (`Misc.v`) | the Zfa constants as Flocq values |

Flags: NV and DZ as RISC-V specifies per op; OF, UF (tininess after rounding) and NX from
`Flags.roundFlags` of the exact real result.

Hypotheses beyond the format condition:

- `CvtIF`, `CvtFI`: `1 <= wlen <= xlen` and `xlen + 4 <= 7 * 2^(e-1)` (`wlen` is the narrow
  integer width, RISC-V W = 32).
- `CvtFF`: the format condition for both formats.
- All others: none.

## Design notes

### Exponent modes and the reference model

Exponents are kept BIASED inside the core (`FpCore` with mode `true`, the hardware model used by
the units): no bias subtraction at unpack and no bias addition at pack; MUL / FMA subtract, DIV /
SQRT add, and the narrow conversions rebias once.  Mode `false` is the readable unbiased reference
model (`FpCoreRef.v`: `fpuComputeRef := fpuCompute false`, `cvtFFRef := cvtFF false`).  Both modes
share every definition, so the significand datapath is the same code.  The mode is the first
argument of every core and spec definition that depends on it.

### Zfa FLI (load FP immediate)

FLI is not an FPU operation: it reads no FP register, raises no flag and needs no rounding, so it is
not in the operation union and never goes through `fpuIssue` or a unit.  It is a register write of
a constant, like a move.  The library provides the constant table; the parent core does the write.

- `FpCore.fliConstE e f ty idx` : `Expr ty (Bit (f + e + 1))` -- entry `idx` (5 bits) of the Zfa
  table, encoded in format `(e, f)`: -1.0, the minimum positive normal, 2^-16, 2^-15, 2^-8, 2^-7,
  0.0625 ... 256, 2^15, 2^16, +inf, the canonical NaN.  A value above the format's range gives +inf
  (only binary16 entry 29, 2^16).
- `SpecFpu.fliConst idx` : `Expr ty (Bit flen)` -- the same in the own format `F`.

How the parent executes FLI.fmt rd, idx:

1. Own format (`fmt = F`): compute `v := fliConst idx` and write it to `rd`.
   - Against the spec: `fpuWrite (#rd) v` (sets `fs` to Dirty).
   - Against the pipelined FPU: `fpuWriteT rd v`, which returns `false` (and changes
     nothing) while `rd` is still the destination of an operation in flight; retry until it
     returns `true`, exactly as for FMV.W.X / FP loads.
2. A narrow format `G` in `narrow`: NaN-box the narrow constant,
   `v := boxTo G (fliConstE (fmtE G) (fmtF G) _ idx)`, then write it as above.

Example (own format binary32, `narrow = [FmtH]`): FLI.S rd, 16 writes `0x3f800000` (1.0);
FLI.H rd, 16 writes `boxTo FmtH 0x3c00`.

The table carries no proof obligation in the contract because the FPU never computes it:
the parent's write is an ordinary `fpuWrite` / `fpuWriteT`.  Its values are proved against Flocq
(`fli_flocq` in `FlocqProof/Misc.v`) and tested against an exact Python encoder
(`python3 Test/fptest.py fli <e> <f>`).

## Files

| File | Contents |
|---|---|
| `FpCore.v` | Single-format arithmetic over the decoded operation `FpOpDK`, with exponent mode `bm`: unpack, rounding (`roundPack`, `normRound`), ADD/SUB, MUL, FMA, DIV, SQRT, MIN/MAX (+ Zfa), SGNJ*, FCVT to/from integers, FEQ/FLT/FLE (+ Zfa), FCLASS, Zfa FROUND/FROUNDNX; the cores by execution unit (`fmaSpec`, `quickFSpec`, `toIntSpec`, `divSpec`, `sqrtSpec`) and their dispatch (`fpuCompute`); FCVT between formats (`cvtFF`); Zfa FLI table (`fliConstE`). |
| `FpCoreRef.v` | The unbiased reference core: `fpuComputeRef := fpuCompute false`, `cvtFFRef := cvtFF false`. |
| `SpecFpu.v` | Register-level spec: FP register list `fpr_0..fpr_1f`, `frm`, `fflags`, `fs`; actions `fpuExec`, `fpuRead`/`fpuWrite`, `fcsrRead`/`fcsrWrite`, `frm*`, `fflags*`, `fs*`; operation union `FpuOpK` and its decoder `decodeOp`; own-format ops plus narrow conversions (`narrowSel`), NaN-boxing (`boxTo`), Zfa FLI constants (`fliConst`); Gallina semantics of the actions (`execSem`, ...). |
| `ImplFpuUnits.v` | Staged units: the FMA pipe (`stagedPipe`, with its finish in two steps), divide and square root alone and as one unit on shared registers (`stagedIter`).  The to-integer conversion with one shifter (`fpToIntH`, `toIntCoreH`). |
| `FpuArch.v` | Architectural FP state shared by spec and impl (`fpuArchTree`), with Gallina views. |
| `FpuFU.v` | FU interface (`FU`) and fus: `pipeFU` (multiplier pipeline, then the register between the two finish steps), `quickFU` (quick f-result ops and the shared narrow converter `cvtOut`), `dsFU` (divide / square root); `fpuFUs`; `intOutOfT` (integer results, computed by `intCompRule` from the latched operation). |
| `ImplFpu.v` | Pipelined FPU: scoreboard (`pend`, `lpend`; RAW/WAW only), integer-result latch and queue (`ctl.int`, `intCompRule`), fus, out-of-order write-back; interface with ready flags (`fpuIssue`, `fpuIntResp`, `fpuReserve`/`fpuFill`/`fpuCancel`, `fpuReadT`/`fpuWriteT`, CSR/FS accessors); internal rules `fpuImplRules`. |
| `Proof/ExpShift.v` | Bit-vector facts for exponent offsets (`shiftV`, `InRange`). |
| `Proof/FmaStagesProof.v` | The FMA finish in two steps equals the finish in one (`fmaStages_eq`). |
| `Proof/CvtSplitProof.v` | A format conversion in two parts equals `cvtFF` (`cvtFF_split`). |
| `Proof/CvtWidenProof.v` | Widening without a clamp: `cvtWiden` then `cvtWideFin` equals `cvtPre` (`cvtPre_widen_unpack`); range of an unpacked exponent (`fpUnpack_exp_rng`). |
| `Proof/ToIntShiftProof.v` | The one-shifter float-to-integer conversion equals the core's (`fpToIntH_eq`, `toIntCoreH_eq`). |
| `Proof/FpuUnitsProof.v` | The staged units compute their cores; controller theorems. |
| `Proof/FpCoreRefProof.v` | Exponent-mode equivalence (`fpuCompute_bm_equiv`, `cvtFF_bm_equiv`, `fpuComputeRef_equiv`, `cvtFFRef_equiv`). |
| `Proof/FpuArchLemmas.v`, `Proof/SpecFpuLemmas.v` | Arch and spec actions in terms of Gallina semantics; decoding a built operation union; a result does not depend on a source the operation does not read (`execResOf_mask`); an operation commutes with a write to a register it does not touch (`execSem_setFpr_comm_used`). |
| `Proof/FpuFUProof.v` | `FUOk`: each fu is a FIFO whose head computes `SpecFpu.execResOf`; instances for all fus.  `intOutOf`, the reference integer-result function (the core's `toIntSpec` of an input); `intOut_spec`: it computes the spec's integer result and flags. |
| `Proof/BitVecLemmas.v`, `Proof/ImplFpuLemmas.v` | Scoreboard bit vectors; the integer queue (`IntqHolds`); forward lemmas for every impl action and rule. |
| `Proof/RelFpu.v` | Relation `RelC` between an impl state and a base spec state plus a ghost `g` of the operations accepted since, in program order; `foldSem g sigma` is the spec state with all of them applied; preservation lemmas `relC_*`. |
| `Proof/SpecFpuRef.v` | `FmtOk`, `FmtOk_std`, `execResOf_ref` (reference and biased spec results agree). |
| `Proof/FpuContract.v` | The interface contract: `FpuAbs`, `FpuView`, the `*Step` relations, `fpu_contract`, `fpu_contract_ref`; `fpuFUsP_wf`. |
| `Proof/FpuLoad.v` | A load is one atomic write: from `fpuReserve rd` to `fpuFill rd v`, the state with `v` already in `rd` (`filled`) moves by the spec's own functions (`reserve_filled`, `*_filled`, `fill_filled`). |
| `FlocqProof/Glue.v` | Bits <-> Flocq `BinarySingleNaN` floats via Flocq's encoding (`toB`, `ofB`), rounding modes (`modeOf`), Flocq side conditions. |
| `FlocqProof/Flags.v` | IEEE flag spec from Flocq's real values (`roundFlags`, `finiteFlags`) and the RISC-V `fflags` encoding (`mkFl`). |
| `FlocqProof/Decode.v` | `B2SF (toB x)` from the sign / exponent / fraction fields; `ofB (toB x) = x` for non-NaN `x`. |
| `FlocqProof/RoundBits.v` | `roundPack` (reference mode) as an integer model (`roundPack_Z`). |
| `FlocqProof/RoundLoc.v` | Guard / round-sticky locations and Flocq rounding in every mode (`round_at`). |
| `FlocqProof/RoundCore.v` | The integer model is Flocq's rounding: value, overflow, flags, result bits (`rp_result`, `rp_flags`). |
| `FlocqProof/NormRound.v` | `clz`, `normRound` = `roundPack` on the normalized window, location transfer. |
| `FlocqProof/Unpack.v` | `fpUnpack` against the fields: class flags, normalized significand and exponent. |
| `FlocqProof/` `Mul.v`, `Add.v`, `Div.v`, `Sqrt.v`, `Fma.v`, `FmaAlign.v`, `CvtIF.v`, `CvtRound.v`, `CvtFF.v`, `CvtFI.v`, `Misc.v` | The per-op theorems against Flocq (table above) and their helpers. |
| `FlocqProof/SpecIeee.v` | From a packet to the IEEE theorems.  `execResOf_<family>`: the spec's result for a packet of each own-format family is that family's reference-core call.  `spec_<instruction>_ieee`: its fields are those of Flocq's operation, for every family.  `execSem_res`, `applyRes_f`, `applyRes_x`: from the result to the state (`spec_fadd_state` for FADD). |
| `Test/fptest.py` | Differential test of `FpCore` (all families incl. Zfa, `cvtFF`, the FLI table) against an exact-rational Python reference, evaluated with `vm_compute` (RISC-V: `wlen = 32`); `FPTEST_BM=false` tests the reference model. |

Generic building blocks, not specific to floating point, are in the sibling library `../Common`
(logical name `Common`):

| File | Contents |
|---|---|
| `Util.v` | Width-generic helpers (`zext`, `sext`, `trunc`, `cst`, `clz`, `Slt`). |
| `ShiftFifo.v` | Shifting FIFO of any capacity. |
| `ImplStaged.v` | Generic pipelined / iterative staged controllers. |
| `IntMul.v` | Unsigned shift-and-add multiplier core. |
| `Proof/ShiftFifoLemmas.v`, `Proof/FifoGen.v` | The FIFO: 1-entry lemmas; any capacity, in terms of the list of its contents (`fifo_to_list`). |
| `Proof/ImplStagedProof.v`, `Proof/StagedQueue.v` | The staged controllers; their queue view (`PipeHolds`, `IterHolds`). |
| `Proof/IntMulProof.v` | The multiplier. |
| `Proof/UtilLemmas.v` | Evaluation of the helpers (widths and casts, `Sub` / `Slt` / `bitSet` / `clz`). |

## Build and test

Needs Rocq, its Stdlib and Flocq; the build uses the `rocq` found on `PATH` (or in `COQBIN`).
`make coq` builds Guru, `../Common`, the FPU, its proofs and `FlocqProof/`.

```
make coq
python3 Test/fptest.py 8 23 3000 1 64          # single format (e, f), n cases, seed, xlen
python3 Test/fptest.py cvt 11 52 8 23 2000 2    # cvtFF from (e1, f1) to (e2, f2)
python3 Test/fptest.py fli 8 23                  # the Zfa FLI table
FPTEST_BM=false python3 Test/fptest.py 5 10 2000 3   # the same tests on the reference model
```

## Use of AI

AI was used to generate all the proofs.  The files of `../Common` (`ShiftFifo.v`, `ImplStaged.v`, `IntMul.v`) and their proofs
(`Proof/ShiftFifoLemmas.v`, `Proof/FifoGen.v`, `Proof/ImplStagedProof.v`, `Proof/IntMulProof.v`) were adapted
from https://github.com/OpenSeCura/cheriot, where the designs were handwritten and the proofs
were generated by AI.

`FpCore.v`, which specifies the operations and is parameterized on whether exponents are kept
biased, and `SpecFpu.v`, which specifies the FPU's architectural state and how the operations
update it, were both generated by AI and reviewed by humans.  One later AI change has not been
reviewed by humans yet:

- In `FpCore.v`, the grouping of the operations by execution unit (`fmaInfoOf`, `fmaFinishCore`,
  `quickFCore`, `toIntCore`) and the dispatch in `fpuCompute`.  The operation functions themselves
  (`addCore`, `mulFinish`, `fpToInt`, ...) are unchanged, and every operation is still proved
  against its Flocq-based specification through the new dispatch.

The Flocq-side specifications were written or reviewed by humans.  Most of them are existing
functions of the Flocq library (`Bplus`, `Bmult`, ...); those that Flocq does not provide (for
example the exception flags, the saturating conversion to integers and the RISC-V NaN rules) were
written on top of Flocq's definitions.  Each operation of `FpCore.v` in its reference (unbiased)
mode is proved by AI against the corresponding specification.

In short, the combinational operations of the AI-generated `FpCore.v` are proved against
Flocq-based specifications written or reviewed by humans.  The atomic architectural updates of the
AI-generated `SpecFpu.v` were reviewed by humans, and the AI-generated multicycle / pipelined FPU
implementation is proved by AI against them.
