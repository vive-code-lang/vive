-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Laws

/-! A schedule of front and back observations partitions the original
    logical nodes into emitted nodes and an unvisited segment. Exhausted
    calls preserve the token and return an ordinary refusal. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
def visits (xs : List Node) : List Bool → List (Option Node)
  | [] => []
  | b::bs => pick b xs :: visits (rest b xs) bs
def pending (xs : List Node) : List Bool → List Node
  | [] => xs
  | b::bs => pending (rest b xs) bs
def taken (xs : List Node) (bs : List Bool) := (visits xs bs).filterMap id
def finish (w : Window) : List Bool → Window
  | [] => w
  | b::bs => finish (w.next b) bs

theorem peel (xs : List Node) (b : Bool) : ((pick b xs).toList ++ rest b xs).Perm xs := by
  unfold pick rest orient
  cases b
  · cases xs <;> rfl
  · simp only [↓reduceIte]
    have incl : ((xs.reverse.head?).toList ++ xs.reverse.tail.reverse).Perm xs.reverse := by
      cases xs.reverse with
      | nil => rfl
      | cons n ns => exact (List.reverse_perm ns).cons n
    exact incl.trans (List.reverse_perm _)
@[simp] theorem rest_size (b : Bool) (xs : List Node) : (rest b xs).length=xs.length-1 := by
  cases b <;> simp [rest,orient]
theorem fewer (bs : List Bool) (xs : List Node) : (pending xs bs).length=xs.length-bs.length := by
  induction bs generalizing xs with
  | nil => rfl
  | cons b bs ih => simp [pending,ih]; omega
@[simp] theorem finish_state (w : Window) (bs : List Bool) : (finish w bs).toState=w.toState := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih => rw [finish,ih]; rfl
@[simp] theorem finish_items (w : Window) (bs : List Bool) : (finish w bs).items=pending w.items bs := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih => rw [finish,ih]; rfl
theorem partition (bs : List Bool) (xs : List Node) : (taken xs bs ++ pending xs bs).Perm xs := by
  induction bs generalizing xs with
  | nil => rfl
  | cons b bs ih =>
    have peel_ := peel xs b
    have both := ((ih (rest b xs)).append_left (pick b xs).toList).trans peel_
    unfold taken at both ⊢
    cases p : pick b xs <;> simpa [pending,visits,p] using both
theorem exhausted (h : xs.length≤bs.length) : (taken xs bs).Perm xs := by
  have stop : pending xs bs=[] := List.length_eq_zero_iff.mp (by rw [fewer]; omega)
  simpa [stop] using partition bs xs
def ended (w : Window) (bs : List Bool) := (finish w bs).token
theorem left (w : Window) (bs : List Bool) : (ended w bs).left.toNat=w.items.length-bs.length := by
  rw [ended,(finish w bs).valid.size,finish_items,fewer]

/-- Each observed call uses the token, memory and list returned to the
    caller by the preceding call. The predicate instantiates a selected
    worker, including its sufficient instruction count. -/
inductive Replay (x : State) (runs : Bool → Adapter.Call → Prop) :
    Iter → List Bool → Iter → List (Option Node) → Prop
  | done : Replay x runs i [] i []
  | next : runs b (action x i j item) → Replay x runs j bs k items → Replay x runs i (b::bs) k (item::items)
theorem walk (runs : Bool → Adapter.Call → Prop) (exec : ∀ b w, runs b (Window.step b w))
    (w : Window) (bs : List Bool) :
    Replay w.toState runs w.token bs (ended w bs) (visits w.items bs) := by
  induction bs generalizing w with
  | nil => exact .done
  | cons b bs ih => exact .next (exec b w) (ih (w.next b))
end Linked

end Vive.Core.Reference.Library.Collection
