-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.State
import Vive.Core.Reference.Library.Call

namespace Vive.Core.Reference.Library

theorem Prefix.set (prefix_ : Prefix out full) (i : Nat) (v : Option Value) :
    Prefix (out.set! i v) (full.set! i v) := by
  unfold Prefix
  apply List.ext_getElem?
  intro j
  by_cases h : j < out.size
  · have fits := Nat.lt_of_lt_of_le h prefix_.size
    simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds,List.getElem?_take,h,↓reduceIte,Array.getElem?_toList]
    by_cases eq : i = j
    · simp [eq,h,fits]
    · simp only [Array.getElem?_setIfInBounds_ne eq,prefix_.get j h]
  · simp [Array.set!_eq_setIfInBounds,List.getElem?_take,h,Nat.le_of_not_gt h]

namespace Adapter
variable {I W V : Type}

/-- The worker receives a symbolic argument vector. Resuming restores
    the caller's actuals from its public result prefix and any parents
    saved by window preflight. -/
structure Binding (e : I → Env W V) (s : Template W V) (args : List Nat) (windows : List CallWindow) where
  passed : Template W V
  resumed : Template W V → Template W V
  parents : I → List (Nat × ByteView)
  prepare : ∀ x, prepareCall ((e x).slots s) args windows = .ok (some ((e x).slots passed,parents x))
  resume : ∀ x out, args.length ≤ out.size → ∀ slots, Prefix ((e x).slots out) slots →
    restoreArgs (moveArgs ((e x).slots s) args) args (restoreParents (parents x) slots) = (e x).slots (resumed out)

def Binding.whole (e : I → Env W V) (s : Template W V) (args : List Nat) : Binding e s args [] where
  passed := s.gather args
  resumed := s.restore args
  parents _ := []
  prepare x := by rw [Env.args]; rfl
  resume x out covers _ values := ((e x).restore s out args covers values).symm

/-- A single window replaces the designated actual at entry. The saved
    parent replaces that same position on both exits. -/
def Binding.single {e : I → Env W V} {s : Template W V} (parent child : V) (view : I → ByteView)
    (source : ∀ x, (e x).object parent = .byteView (view x))
    (ready : ∀ x, prepareCall ((e x).slots s) args [w] =
      .ok (some ((e x).slots ((s.gather args).set! w.position (.object child)),[(w.position,view x)]))) :
    Binding e s args [w] where
  passed := (s.gather args).set! w.position (.object child)
  resumed out := s.restore args (out.set! w.position (.object parent))
  parents x := [(w.position,view x)]
  prepare := ready
  resume x out covers slots values := by
    symm
    apply (e x).restore s (out.set! w.position (.object parent)) args (by simpa using covers)
    rw [Env.put,Env.value,source]
    exact values.set _ _

end Adapter
end Vive.Core.Reference.Library
