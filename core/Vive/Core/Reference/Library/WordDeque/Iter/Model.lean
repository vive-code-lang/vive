-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Window
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.Adapter.Structure

/-! A borrowed step edits only its anchored window. The result is the
    first or last remaining resident, or Empty at exhaustion. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Iter
open Adapter

structure Request (α : Type := UInt64) [Resident α] where
  deq : Ring α
  valid : deq.Valid
  window : Window
  inside : window.Valid deq
  policy : RunPolicy
  mem : Memory

namespace Request
def length (r : Request α) := r.window.left
def front (r : Request α) := r.deq.pos r.window.first
def back (r : Request α) := r.deq.pos r.window.last
def live (r : Request α) := r.window.first < r.window.stop
instance (r : Request α) : Decidable r.live := inferInstanceAs (Decidable (_ < _))
def wraps (r : Request α) := r.front+1 = r.deq.cap
instance (r : Request α) : Decidable r.wraps := inferInstanceAs (Decidable (_ = _))

theorem size (r : Request α) : r.length ≤ r.deq.len := by
  have := r.inside.bound; unfold length Window.left; omega
theorem fits (r : Request α) : r.length < 2^64 := Nat.lt_of_le_of_lt r.size r.valid.length
theorem yes {r : Request α} (ok : r.live) : 0 < r.length := by unfold live length Window.left at *; omega
theorem front_lt {r : Request α} (ok : r.live) : r.front < r.deq.cap :=
  r.valid.position (Nat.lt_of_lt_of_le (r.inside.first_live ok) r.valid.bound)
theorem advance_length {r : Request α} (ok : r.live) : r.window.advance.left = r.length-1 := by
  unfold live at ok; simp [Window.advance,Window.left,length,ok]; omega
theorem retreat_length {r : Request α} (ok : r.live) : r.window.retreat.left = r.length-1 := by
  unfold live at ok; simp [Window.retreat,Window.left,length,ok]; omega
theorem advance_front {r : Request α} (ok : r.live) :
    r.deq.pos r.window.advance.first = if r.wraps then 0 else r.front+1 := by
  have h := r.valid.step (Nat.lt_of_lt_of_le (r.inside.first_live ok) r.valid.bound)
  unfold live at ok; simp only [Window.advance,ok,↓reduceIte,←h]
  rfl
theorem retreat_front {r : Request α} (ok : r.live) : r.deq.pos r.window.retreat.first = r.front := by
  unfold live at ok; simp [Window.retreat,ok,front]
theorem offset {r : Request α} (ok : r.live) : Cycle.after r.deq.cap r.front (r.length-1) = r.back := by
  have idx := Nat.lt_of_lt_of_le (r.inside.last_live ok) r.valid.bound
  have eq : r.window.first+(r.length-1) = r.window.last := by unfold length Window.left Window.last live at *; omega
  have at_ : r.window.first+(r.length-1) < r.deq.cap := by rwa [eq]
  rw [front,r.valid.plus at_,eq]; rfl
end Request

inductive Operation where | len | next | back
  deriving DecidableEq
def Operation.all : List Operation := [.len,.next,.back]
def Operation.name : Operation → String | .len => "iter_len" | .next => "iter_next" | .back => "iter_next_back"
def Operation.nextWindow (r : Request α) : Operation → Window
  | .len => r.window | .next => r.window.advance | .back => r.window.retreat
def Operation.observed (r : Request α) : Operation → Option Value
  | .len => some (.word r.length.toUInt64)
  | .next => if r.live then some (Resident.value (r.deq.get r.window.first)) else none
  | .back => if r.live then some (Resident.value (r.deq.get r.window.last)) else none

def Request.args (r : Request α) := #[some r.deq.view,some (r.window.token r.deq),none,none]
def Operation.output (q : Operation) (r : Request α) :=
  let value := q.observed r
  #[some r.deq.view,some ((q.nextWindow r).token r.deq),word (if value.isSome then 0 else 1),some (value.getD (.word 0))]
def Operation.spec (q : Operation) (r : Request α) : Call := ⟨r.args,r.mem,r.policy,0,true,q.output r,r.mem⟩

theorem Operation.valid (q : Operation) (r : Request α) : (q.nextWindow r).Valid r.deq := by
  cases q
  · exact r.inside
  · exact r.inside.advance
  · exact r.inside.retreat

theorem next (r : Request α) : Operation.next.observed r = (r.window.items r.deq).head?.map Resident.value ∧
    r.window.advance.items r.deq = (r.window.items r.deq).tail := by
  by_cases h : r.live
  · rw [r.inside.front h]; simp [Operation.observed,h]
  · obtain ⟨empty,same,_⟩ := r.inside.exhausted (Nat.le_of_not_gt h)
    simp [Operation.observed,h,empty,same]

theorem back (r : Request α) : Operation.back.observed r = (r.window.items r.deq).getLast?.map Resident.value ∧
    r.window.retreat.items r.deq = (r.window.items r.deq).dropLast := by
  by_cases h : r.live
  · rw [r.inside.back h]; simp [Operation.observed,h]
  · obtain ⟨empty,_,same⟩ := r.inside.exhausted (Nat.le_of_not_gt h)
    simp [Operation.observed,h,empty,same]

def formals := [(Ty.ref ty,true),(Window.ty,true),(Ty.word,false),(Ty.word,false)]
structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  shape : proc.decl.args.map (fun x => (x.ty,x.live)) = formals
  worker : Implementation (q.spec (α:=UInt64)) p proc

end Iter

end Vive.Core.Reference.Library.WordDeque
