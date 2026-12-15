-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operation
import Vive.Analysis.Indexed
import Vive.Analysis.Membership
import Vive.Analysis.Tables

namespace Vive.Core.CallFrame

abbrev Formal := String × Nat

/-- Visit forwarding occurrences in call and operand order. A single
    actual may occupy more than one formal position. -/
@[inline] def forwardsWith (code : Array Instr) (select : String → List Nat → α) (wanted : α → Nat → Bool) :
    List Formal :=
  code.toList.flatMap fun
    | .step (.call name _ args _) .. =>
      let slots := select name args
      Analysis.Indexed.filterMap args fun j a => if wanted slots a then some (name,j) else none
    | _ => []

def forwards (code : Array Instr) (wanted : Nat → Bool) : List Formal :=
  forwardsWith code (fun _ _ => wanted) id

/-- Direct forwarding keeps all actuals. Physical retention excludes projected windows. -/
abbrev targets (exclude : List CallWindow → List Nat) (i : Nat) : Instr → List Formal
  | .step (.call name _ args ws) .. =>
    Analysis.Indexed.filterMap args fun j a =>
      if (exclude ws).contains j then none else if a == i then some (name,j) else none
  | _ => []

def uses (code : Array Instr) (exclude : List CallWindow → List Nat) : Std.HashMap Nat (List Formal) :=
  Analysis.groupRows (code.toList.flatMap fun
    | .step (.call name _ args ws) .. => Analysis.withMembers args.length (exclude ws) fun skip =>
      Analysis.Indexed.filterMap args fun j a => if skip j then none else some (a,(name,j))
    | _ => []) id

theorem uses_eq (code : Array Instr) exclude i :
    (uses code exclude)[i]?.getD [] = code.toList.flatMap (targets exclude i) := by
  rw [uses,Analysis.groupRows_eq,List.map_id,List.filterMap_flatMap]
  congr 1
  funext site
  unfold targets
  split
  · rename_i name ts args ws y n
    simp only [Analysis.Indexed.filterMap,Analysis.withMembers,List.filterMap_filterMap]
    congr 1
    funext pair
    obtain ⟨s,j⟩ := pair
    cases (exclude ws).contains j <;> rfl
  · rfl

/-- The provider supplies opaque protocol signals. For ordinary
    operations only a possible refusal contributes a path. -/
def canRefuse : Op → Bool
  | .protocol _ => true
  | op => op.canTakeFailure

/-- Feasible local edges for the reference machine. Keep success and
refusal separate even if both return to the same instruction. -/
@[inline] abbrev outcomes (ins : Option Instr) (facts : α) (next : Op → Bool → α) : List (Nat × α) :=
  match ins with
  | some (.jump dst) => [(dst,facts)]
  | some (.step op yes no) =>
    (yes,next op true) :: (if canRefuse op then [(no,next op false)] else [])
  | _ => []

theorem outcome {ins : Option Instr} {facts : α} {next : Op → Bool → α}
    (here : ins = some (.step op yes no)) (possible : ok = true ∨ canRefuse op) :
    ((if ok then yes else no), next op ok) ∈ outcomes ins facts next := by
  cases ok <;> simp_all [outcomes]

end Vive.Core.CallFrame
