-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Allocation.Producer
import Vive.Core.Check.Refusals
import Vive.Core.Typing.Frame

/-! Admission checks a resolved instruction sequence and stores a graph
    whose operands have been allocated through SSA. The allocation can
    change read homes. Its ordinary outcome policy uses literal forms,
    key homes, named call targets and the presence of windows. -/

namespace ViveProofs.Typing.Allocation

open Vive.Core

def Allocates (input result : Array Instr) :=
  ∀ pc : Nat, ∃ r : ReadMap, result[pc]? = input[pc]?.map r.instruction

theorem built (d : Proc) (code : Array Instr) (calls : SSA.Signatures) (retained : String → List Nat) :
    Allocates code (SSA.build d code calls retained).frame := SSA.build_reads d code calls retained

theorem Allocates.size (h : Allocates before after) : after.size = before.size := by
  have absent (pc : Nat) : after[pc]? = none ↔ before[pc]? = none := by
    obtain ⟨r, eq⟩ := h pc
    simp [eq]
  simp only [Array.getElem?_eq_none_iff] at absent
  exact Nat.le_antisymm ((absent _).mpr (Nat.le_refl _)) ((absent _).mp (Nat.le_refl _))

def Key : Op → Prop
  | .hash .. | .compareKeys .. | .equal .. => True
  | _ => False

theorem key_eq (r : ReadMap) (key : Key op) : r.operation op = op := by
  unfold Key at key
  split at key <;> first | contradiction | rfl

theorem Allocates.key (h : Allocates before after) (key : Key op) {pc : Nat}
    (source : before[pc]? = some (.step op y n)) : after[pc]? = some (.step op y n) := by
  obtain ⟨r, same⟩ := h pc
  simpa [source, ReadMap.instruction, key_eq r key] using same

/-- The home and every row of a descriptor table are address operands. -/
theorem table_eq (r : ReadMap) : r.operation (.host (.table d home rows)) = .host (.table d home rows) := by
  simp [ReadMap.operation, Operation.mapOperands, Operation.traverse, Id.run, List.mapM_id,
    show r.operand .address = id from rfl, ReadMap.operand]

/-- The immediate source and field projection of a loan are preserved
    by every SSA read renaming. -/
theorem loanSource_eq (r : ReadMap) (op : Op) (ty : Ty := .word) :
    Vive.Core.Typing.loanSource (r.operation op) ty = Vive.Core.Typing.loanSource op ty := by
  cases op <;> try rfl
  case' destination o | object o | host o | protocol o | bank o | caseOf _ _ _ o => cases o <;> try rfl
  rw [table_eq]

/-- The allocated instruction retains the address of the backing slot.
    This also applies to a loan into an inline copy of an array. -/
theorem Allocates.loan {pc : Nat} (h : Allocates before after) (atPC : before[pc]? = some (.step op y n)) :
    ∃ mapped, after[pc]? = some (.step mapped y n) ∧
      ∀ ty, Vive.Core.Typing.loanSource mapped ty = Vive.Core.Typing.loanSource op ty := by
  obtain ⟨r,eq⟩ := h pc
  exact ⟨r.operation op,by simpa [atPC,ReadMap.instruction] using eq,fun ty => loanSource_eq _ _ ty⟩

theorem build_loan {pc : Nat} (d : Proc) (code : Array Instr) (calls : SSA.Signatures)
    (retained : String → List Nat) (atPC : code[pc]? = some (.step op y n)) :
    ∃ mapped, (SSA.build d code calls retained).frame[pc]? = some (.step mapped y n) ∧
      ∀ ty, Vive.Core.Typing.loanSource mapped ty = Vive.Core.Typing.loanSource op ty :=
  (built d code calls retained).loan atPC

theorem canTakeFailure_eq (r : ReadMap) (op : Op) :
    (r.operation op).canTakeFailure = op.canTakeFailure := by
  cases op <;> try rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> rfl
  case scalar _ expr =>
    cases expr <;> try rfl
    case octetOfWord a => cases a <;> rfl
    case fromBits precision a => cases precision <;> cases a <;> rfl
  case openScalar _ fn args =>
    simp only [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id]
    cases fn <;> try rfl
    rename_i f
    cases f <;> try rfl
    cases args <;> try rfl
    rename_i first _
    cases first <;> rfl
  case divmod _ _ _ divisor | compactOpen _ _ divisor => cases divisor <;> rfl

theorem map_call (r : ReadMap) :
    r.operation (.call n ts args ws) = .call n ts args
      (ws.map fun w => {w with start := r.argument w.start, count := r.argument w.count}) := r.call

theorem mayRefuse_eq (d : Proc) (r : ReadMap) (op : Op) :
    d.mayRefuse quiet pc (r.operation op) = d.mayRefuse quiet pc op := by
  cases op <;> try rfl
  case destination op | object op | host op | protocol op | bank op => cases op <;> rfl
  case call name types args windows => rw [map_call]; cases windows <;> rfl
  case scalar d expr => exact canTakeFailure_eq r (.scalar d expr)
  case openScalar d fn args => exact canTakeFailure_eq r (.openScalar d fn args)
  case divmod q m a b => exact canTakeFailure_eq r (.divmod q m a b)
  case compactOpen d b i => exact canTakeFailure_eq r (.compactOpen d b i)

theorem successors_eq (r : ReadMap) (ins : Instr) :
    (r.instruction ins).successors = ins.successors := by
  cases ins <;> simp [ReadMap.instruction, Instr.successors, Instr.edges, canTakeFailure_eq]

/-- All ordinary control-flow successors are identical before and after
    SSA naming and frame allocation. This includes reflexive keys and
    literal divisors. -/
theorem Allocates.successors (h : Allocates before after) (pc : Nat) :
    after[pc]?.map Instr.successors = before[pc]?.map Instr.successors := by
  obtain ⟨r, eq⟩ := h pc
  rw [eq]
  cases before[pc]? <;> simp [successors_eq]

/-- A site's feasibility, with the same procedure and call policy. -/
theorem Allocates.step (d : Proc) (h : Allocates before after) {pc : Nat}
    (atPC : before[pc]? = some (.step op y n)) :
    ∃ next, after[pc]? = some (.step next y n) ∧ d.mayRefuse quiet pc next = d.mayRefuse quiet pc op := by
  obtain ⟨r, eq⟩ := h pc
  exact ⟨r.operation op, by simpa [atPC, ReadMap.instruction] using eq, mayRefuse_eq _ _ _⟩

theorem Allocates.any_eq (h : Allocates before after) (test : Instr → Bool)
    (preserved : ∀ (r : ReadMap) ins, test (r.instruction ins) = test ins) :
    after.any test = before.any test := by
  have same (pc) (a : pc < after.size) (b : pc < before.size) : test after[pc] = test before[pc] := by
    obtain ⟨r, eq⟩ := h pc
    simp [a, b] at eq
    rw [eq, preserved]
  apply Bool.eq_iff_iff.mpr
  simp only [Array.any_eq_true]
  constructor
  · rintro ⟨pc, ha, hit⟩
    have hb : pc < before.size := by rwa [← h.size]
    exact ⟨pc, hb, (same pc ha hb) ▸ hit⟩
  · rintro ⟨pc, hb, hit⟩
    have ha : pc < after.size := by rwa [h.size]
    exact ⟨pc, ha, (same pc ha hb).symm ▸ hit⟩

/-- The pre-allocation call policy is valid for the allocated body. -/
theorem Allocates.fixed_exit (h : Allocates before after) (d : Proc) :
    d.fixedExit after = d.fixedExit before := by
  have nil : after.isEmpty = before.isEmpty := by simp [Array.isEmpty, h.size]
  have tag := h.any_eq (fun ins => ins matches .ret false) (by
    intro r ins; cases ins <;> rfl)
  unfold Proc.fixedExit Proc.withoutRefusal
  split
  · rfl
  · rw [nil]
    exact congrArg (fun x => d.linkageOrigin.isNone && (!d.policyDefault || d.params.isEmpty) &&
      (!before.isEmpty && !x)) tag

end ViveProofs.Typing.Allocation
