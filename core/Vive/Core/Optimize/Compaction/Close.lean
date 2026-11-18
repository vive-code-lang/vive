import Vive.Core.IR.Program

/-! Select exhausted compaction closes from their incoming control-flow edges. -/
namespace Vive.Core.CursorClose

/-- Only a failed next or a refused self close may enter the selected close. -/
def incoming (target cursor pred : Nat) : Instr → Bool
  | .step (.compactNext c _) yes no =>
    if yes = target ∨ no = target then
      decide (c = cursor ∧ yes ≠ target ∧ no = target)
    else true
  | .step (.compactClose _ c) yes no =>
      decide (yes ≠ target ∧ (no ≠ target ∨ (pred = target ∧ c = cursor)))
  | .step _ yes no => decide (yes ≠ target ∧ no ≠ target)
  | .jump dst => decide (dst ≠ target)
  | _ => true

structure Certificate (proc : CheckedProc) (pc cursor : Nat) : Type where
  nonentry : pc ≠ 0
  edges : proc.code.toList.zipIdx.all (fun (ins,pred) => incoming pc cursor pred ins) = true

def certify (proc : CheckedProc) (pc cursor : Nat) : Option (Certificate proc pc cursor) :=
  if safe : pc ≠ 0 ∧ proc.code.toList.zipIdx.all (fun (ins,pred) => incoming pc cursor pred ins) = true then
    some ⟨safe.1,safe.2⟩
  else none

def admits (proc : CheckedProc) (pc cursor : Nat) : Bool := (certify proc pc cursor).isSome

end Vive.Core.CursorClose
