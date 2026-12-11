-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas
import Vive.Analysis.LoopGuard

namespace Vive.Core.Loops

/-- A guarded traversal numbers its entry zero and retains the original PCs of
    all the other instructions. Leaving this set resumes the checked graph. -/
structure Projection where
  private mk ::
  first : Nat
  pcs : Array Nat
  private positions : Std.HashMap Nat Nat
  private indexed : ∀ (pc i : Nat), positions[pc]? = some i → pcs[i]? = some pc
  private entry : positions[first]? = some 0

private structure Index where
  pcs : Array Nat := #[]
  positions : Std.HashMap Nat Nat := {}
  indexed : ∀ (pc i : Nat), positions[pc]? = some i → pcs[i]? = some pc := by simp

private def Index.insert (xs : Index) (pc : Nat) : Index :=
  if xs.positions.contains pc then xs else
  { pcs := xs.pcs.push pc
    positions := xs.positions.insert pc xs.pcs.size
    indexed := by
      intro k i found
      by_cases same : pc = k
      · subst k
        simp at found
        subst i
        simp
      · have old : xs.positions[k]? = some i := by simpa [Std.HashMap.getElem?_insert, same] using found
        have atPC := xs.indexed k i old
        have inside := (Array.getElem?_eq_some_iff.mp atPC).1
        simpa [Array.getElem?_push, inside, Nat.ne_of_lt inside] using atPC }

def Projection.ofPCs (first : Nat) (members : Array Nat) : Option { r : Projection // r.first = first } := do
  let index := members.foldl Index.insert (({} : Index).insert first)
  if h : index.positions[first]? = some 0 then return ⟨⟨first,index.pcs,index.positions,index.indexed,h⟩,rfl⟩
  none

@[inline] def Projection.position? (r : Projection) (pc : Nat) := r.positions[pc]?
@[inline] def Projection.contains (r : Projection) (pc : Nat) := r.positions.contains pc

theorem Projection.position_hit (r : Projection) (atPC : r.position? pc = some i) :
    r.pcs[i]? = some pc := r.indexed pc i atPC

theorem Projection.position_first (r : Projection) : r.position? r.first = some 0 := r.entry

def Projection.target (r : Projection) := Analysis.LoopVersion.target r.contains

end Vive.Core.Loops
