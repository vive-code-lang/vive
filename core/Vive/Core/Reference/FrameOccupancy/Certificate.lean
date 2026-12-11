import Vive.Core.Check.Flow
import Vive.Core.Reference.FrameOccupancy

/-! Check actual per-instruction states and return a proof for the covered fragment. -/
namespace Vive.Core.Reference.FrameOccupancy
open Check Reference

private def supported : Op → Bool
  | .alloc .. | .move .. | .drop .. | .cmp .. => true
  | _ => false

private theorem supported_kind (h : supported op = true) : Transfer op := by
  cases op <;> first | constructor | contradiction

private def EdgeAt (source : Program) (proc : CheckedProc) (states : Nat → Check.Live)
    (pc : Nat) : Instr → Prop
  | .jump dst => Refines (states pc) (states dst)
  | .step op yes no => match Check.effect source proc.decl (states pc) op with
    | .error _ => False
    | .ok (good,bad) => supported op = true ∧ Refines good (states yes) ∧
        (op.canTakeFailure = true → Refines bad (states no))
  | .ret ok => Check.checkReturn proc.decl (states pc) ok = .ok ()
  | .fault => True

local instance {α : Type} [DecidableEq α] (r : Result α) (x : α) : Decidable (r = .ok x) :=
  match r with
  | .error _ => isFalse fun h => nomatch h
  | .ok y => if h : y = x then isTrue (congrArg Except.ok h) else isFalse fun same => h (Except.ok.inj same)

private instance edgeDecidable {source : Program} {proc : CheckedProc} {states : Nat → Check.Live}
    {pc : Nat} {instr : Instr} : Decidable (EdgeAt source proc states pc instr) := by
  cases instr with
  | jump => simp only [EdgeAt]; infer_instance
  | fault => simp only [EdgeAt]; infer_instance
  | ret => simp only [EdgeAt]; infer_instance
  | step op yes no =>
    simp only [EdgeAt]
    cases Check.effect source proc.decl (states pc) op with
    | error => exact isFalse id
    | ok edges => obtain ⟨good,bad⟩ := edges; infer_instance

private theorem table_fact {proc : CheckedProc} {states : Nat → Check.Live}
    (all : ∀ i : Fin proc.code.size, EdgeAt source proc states i proc.code[i])
    {pc : Nat} (site : proc.code[pc]? = some instr) : EdgeAt source proc states pc instr := by
  by_cases inside : pc < proc.code.size
  · rw [getElem?_pos proc.code pc inside] at site
    cases site
    exact all ⟨pc,inside⟩
  · simp [getElem?_neg proc.code pc inside] at site

private theorem checked_body {source : Program} {proc : CheckedProc} {states : Nat → Check.Live}
    (declared : Check.checkSlotDeclarations source proc.decl = .ok ())
    (entryOK : proc.decl.slots.toArray.mapM (Check.entrySlot proc.decl) = .ok (states 0))
    (all : ∀ i : Fin proc.code.size, EdgeAt source proc states i proc.code[i]) : Body source proc states := by
  refine ⟨declared,entryOK, ?_, ?_, ?_⟩
  · intro pc dst site
    exact table_fact all site
  · intro pc op yes no site
    have fact := table_fact all site
    simp only [EdgeAt] at fact
    cases checked : Check.effect source proc.decl (states pc) op with
    | error e => rw [checked] at fact; contradiction
    | ok edges =>
      obtain ⟨good,bad⟩ := edges
      simp only [checked] at fact
      exact ⟨supported_kind fact.1,good,bad,rfl,fact.2⟩
  · intro pc ok site
    exact table_fact all site

/-- Read the states from the ordinary checker. Return a proof when each resource
    edge supports the definite occupancy facts recorded at its successor. -/
def certify? (source : Program) (proc : CheckedProc) :
    Option {states : Nat → Check.Live // Body source proc states} := do
  let records ← (Check.flowStates source proc.decl proc.code).toOption
  let states := fun pc : Nat => records[pc]?.join.getD #[]
  if declared : Check.checkSlotDeclarations source proc.decl = .ok () then
    if init : proc.decl.slots.toArray.mapM (Check.entrySlot proc.decl) = .ok (states 0) then
      if facts : ∀ i : Fin proc.code.size, EdgeAt source proc states i proc.code[i] then
        return ⟨states, checked_body declared init facts⟩
  none

end Vive.Core.Reference.FrameOccupancy
