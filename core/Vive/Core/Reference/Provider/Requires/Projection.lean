-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Requires.Trail

/-! Match a physical instruction graph to the control points of a
    provider protocol. Extra unconditional jumps carry the same
    assertion as their destination. Both successors of every other
    instruction must agree with the protocol under the chosen map.
    Candidate discovery follows paired edges from the two entries.
    The final check independently validates the whole map. -/
namespace Vive.Core.Reference.Provider.Requires

namespace Projection

def rename (point : Nat → Nat) : Instr → Instr
  | .step op y n => .step op (point y) (point n)
  | .jump i => .jump (point i)
  | ins => ins

def silent (point : Nat → Nat) (i : Nat) : Instr → Bool
  | .jump j => point i == point j
  | _ => false

def matches_ (code : List Instr) (point : Nat → Nat) (i : Nat) (ins : Instr) :=
  code[point i]? = some (rename point ins) ∨ silent point i ins
instance [DecidableEq Instr] : Decidable (matches_ code point i ins) := by unfold matches_; infer_instance

private def edges (i : Nat) : Option Instr → Option Instr → List (Nat × Nat)
  | some (.step _ y n), some (.step _ a b) => [(y,a),(n,b)]
  | some (.jump j), some (.jump k) => [(j,k)]
  | some (.jump j), _ => [(j,i)]
  | _,_ => []

private def discover (actual : Array Instr) (code : List Instr) (found : List (Nat × Nat)) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0,_ | _,[] => found
  | n+1,(i,j)::todo =>
    if (found.lookup i).isSome then discover actual code found n todo
    else discover actual code ((i,j)::found) n (edges j actual[i]? code[j]? ++ todo)

def candidate (actual : Array Instr) (code : List Instr) : Nat → Nat :=
  let table := discover actual code [] (2*actual.size+1) [(0,0)]
  fun i => (table.lookup i).getD i

end Projection

structure Projection (actual : Array Instr) (code : List Instr) where
  point : Nat → Nat
  first : point 0 = 0
  matched : ∀ (i : Nat) ins, actual[i]? = some ins → Projection.matches_ code point i ins

def projection? [DecidableEq Instr] (actual : Array Instr) (code : List Instr) : Option (Projection actual code) :=
  let at_ := Projection.candidate actual code
  if good : at_ 0 = 0 ∧ ∀ v ∈ actual.toList.zipIdx, Projection.matches_ code at_ v.2 v.1 then
    some ⟨at_,good.1,fun i ins pos => good.2 (ins,i) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using pos))⟩
  else none

theorem Projection.returns (r : Projection actual code) (at_ : actual[i]? = some (.ret tag)) :
    code[r.point i]? = some (.ret tag) :=
  (r.matched i _ at_).resolve_right (by simp [silent])

end Vive.Core.Reference.Provider.Requires
