-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Arrays.Region

namespace Vive.Core.Native.ObjectC.Arrays
open Reference
open Machine (Scope Cells Match Packed Segment)
open Locals (Bound Frozen)
open C.Objects.Arrays (Elements)
open C.Objects.Machine (Loan)
variable {p : Loan} {t : ObjectShape} {ctx : Scope} {s : Slots} {c : Cells} {cells next : Subarray Value} {e : Elements}
open C.Objects.Arrays (Action)
open Machine (writesSlot)
open Locals (after free)

def Kept (i j : Option Nat) (c d : Cells) :=
  ∀ k, i ≠ some k → j ≠ some k → d[k]? = c[k]?

theorem Kept.same : Kept i j c c := fun _ _ _ => rfl

theorem Kept.first : Kept (some i) j c (c.set! i v) := by
  intro k own _
  exact Array.getElem?_setIfInBounds_ne (fun eq => own (congrArg some eq))

theorem Kept.both : Kept (some i) (some j) c ((c.set! i v).set! j w) := by
  intro k a b
  exact Eq.trans (Array.getElem?_setIfInBounds_ne (fun eq => b (congrArg some eq)))
    (Array.getElem?_setIfInBounds_ne (fun eq => a (congrArg some eq)))

def Follows (passed need : Nat → Prop) (ctx : Scope) (base : C.Objects.Machine.Bases) (m : Memory) (c : Cells) (outer : List Cells)
    (pins : List Nat) (op : Core.Op) (action : Action) (out : Effect) (y n : String) :=
  ∃ vals, out.mem = m ∧ action.eval ctx.vars c outer base m.regions = some ⟨if out.ok then y else n,vals,m.regions⟩ ∧
    Match ctx base m out.slots vals ∧ Frozen passed need ctx vals outer (after pins op out.ok) ∧
    Locals.Signal passed ctx vals outer (after pins op out.ok) ((C.Objects.Locals.Block.sequence action).gives out.ok) ∧
    Kept (writesSlot op) (second op) c vals

theorem noLoan (held : Frozen passed need ctx c outer pins) (write : free pins (some i))
    (value : Machine.introduced none i d) :
    Frozen passed need ctx (c.set! i (some d)) outer (src::pins) ∧
      Locals.Signal passed ctx (c.set! i (some d)) outer (src::pins) (some i) ∧
      Kept (some i) none c (c.set! i (some d)) :=
  ⟨held.update (.set value) write (fun _ h => .tail _ h) (Locals.silent rfl),
   (Locals.silent rfl).given value,.first⟩

theorem assigned (st : Match ctx base m s c) (frozen : Frozen passed need ctx c outer pins) (kind : (ctx.kind i).points)
    (free_ : free pins (some i)) (made : Bound passed ctx c outer (src::pins) p)
    (form : Machine.Holds ctx.alignments base m (ctx.kind i) item_ (.loan p)) :
    Match ctx base m (s.set! i item_) (c.set! i (some (.loan p))) ∧
      Frozen passed need ctx (c.set! i (some (.loan p))) outer (src::pins) ∧
      Locals.Signal passed ctx (c.set! i (some (.loan p))) outer (src::pins) (some i) ∧ Kept (some i) none c (c.set! i (some (.loan p))) := by
  have inside : i < ctx.vars.length := Machine.Scope.visible (by intro eq; simp [eq,Machine.Kind.points] at kind)
  have signal := Locals.pin made kind (by rw [st.size]; exact inside)
  exact ⟨st.updated inside form,frozen.update (.set rfl) free_ (fun _ h => .tail _ h) signal,signal,.first⟩

end Vive.Core.Native.ObjectC.Arrays
