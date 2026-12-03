-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Mutable

/-! Record the exact slot packets at every boundary of a mutable
    walk. The yielded visitor carries the same vacancy that the
    subsequent put fills, and the returned iterator feeds the next step. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Mutable
def given (m : Mutable) := Linked.token m.toWindow
def visiting (m : Mutable) (b : Bool) (n : Node) := caught m.arena n (m.advance b).token
def args (m : Mutable) := #[some m.given,none,none]
def empty (m out : Mutable) := m.toState.call m.args false out.args
def delivers (m : Mutable) (b : Bool) (n : Node) :=
  m.toState.call m.args true #[none,some (m.visiting b n),some n.item]
def returns (m out : Mutable) (b : Bool) (n : Node) (v : Value) :=
  m.toState.call #[some (m.visiting b n),some v,none] true #[none,none,some out.given]
def transit (take : Bool → Adapter.Call → Prop) (put : Adapter.Call → Prop) (f : Replacement)
    (m out : Mutable) (b : Bool) : Option Node → Prop
  | none => take b (empty m out)
  | some n => take b (delivers m b n) ∧ put (returns m out b n (f n))

variable {take : Bool → Adapter.Call → Prop} {put : Adapter.Call → Prop}
variable (t : ∀ b x, take b (Visit.take b x)) (p : ∀ r, put (Visit.put r))
include t p in
theorem realizes (m : Mutable) (b : Bool) (f : Replacement) :
    transit take put f m (m.step b f) b (m.item b) := by
  have one := t b m.toWindow
  unfold Visit.take at one
  unfold step; split <;> rename_i h
  · have live := (moves m.valid b).1
    change observations _ _ _ (m.item b) at live; rw [h] at live
    change m.token.left=0 at live
    have stable : given (advance m b)=given m := by
      change owner _ (Iter.shift m.arena m.token b)=_
      rw [Iter.shift,if_pos live]; rfl
    simp only [h,transit,empty,args,stable]
    rw [h] at one; exact one
  · rename_i v
    rw [h] at one; simp only [h,transit]
    exact ⟨one,p (packet m b v h (f v))⟩

def path (take : Bool → Adapter.Call → Prop) (put : Adapter.Call → Prop) (f : Replacement)
    (m : Mutable) : List Bool → Prop
  | [] => True
  | b::bs =>
    let out := m.step b f
    transit take put f m out b (m.item b) ∧ path take put f out bs
include t p in
theorem traverse (m : Mutable) (f : Replacement) (dirs : List Bool) : path take put f m dirs := by
  induction dirs generalizing m with
  | nil => exact True.intro
  | cons b bs ih => exact ⟨realizes t p m b f,ih _⟩
theorem identity (m : Mutable) (dirs : List Bool) : (m.walk Node.item dirs).toState=m.toState := by
  induction dirs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    rw [walk,ih]; unfold step; split
    · rfl
    · rename_i v picked
      change {m.toState with arena:=m.arena.fill v v.item}=_
      rw [same (Window.resident picked)]
end Mutable
end Linked

end Vive.Core.Reference.Library.Collection
