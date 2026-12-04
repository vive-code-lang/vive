-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Extract

/-! At any finite time the processed prefix is the ordered filter-map
    of the visited input and the rest is the untouched suffix. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Extract
abbrev Filter := Node → Option Value
def updated (f : Filter) (n : Node) := (f n).map n.set
def choice (u : Held) (f : Filter) := (f u.node).elim u.dropped u.kept
def step (s : Scan) (f : Filter) := match e : s.todo with
  | [] => s | n::ns => choice (acquire s n ns e) f
def walk (s : Scan) (f : Filter) : Nat → Scan
  | 0 => s | n+1 => walk (step s f) f n
theorem stop_eq (s : Scan) (f : Filter) (h : s.todo=[]) : step s f=s := by unfold step; split <;> simp_all
@[simp] theorem rest (s : Scan) (f : Filter) : (step s f).todo=s.todo.tail := by
  unfold step; split <;> rename_i e
  · simp [e]
  · rename_i k v; cases t : f k <;> simp [choice,acquire,Held.kept,Held.dropped,e,t]
theorem progress (s : Scan) (f : Filter) : (step s f).prior=s.prior++(s.todo.take 1).filterMap (updated f) := by
  unfold step; split <;> rename_i e
  · simp [e]
  · rename_i k v; cases t : f k <;> simp [updated,choice,acquire,Held.kept,Held.dropped,e,t]
theorem unvisited (s : Scan) (f : Filter) (n : Nat) : (walk s f n).todo=s.todo.drop n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [walk,ih,rest]; cases s.todo <;> simp
theorem candidates (s : Scan) (f : Filter) (n : Nat) : (walk s f n).prior=s.prior++(s.todo.take n).filterMap (updated f) := by
  induction n generalizing s with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,ih,progress,rest,List.append_assoc,←List.filterMap_append]
    cases s.todo <;> simp
def wanted (xs : List Node) (f : Filter) (n : Nat) :=
  (xs.take n).filterMap (updated f) ++ xs.drop n
def exhausted (xs : List Node) (f : Filter) := xs.filterMap (updated f)
def yielded (xs : List Node) (f : Filter) (n : Nat) := (xs.take n).filter (fun x => (f x).isNone)
def result (s : Full) (f : Filter) (n : Nat) := (walk (start s) f n).whole
theorem survivors (s : Full) (f : Filter) (n : Nat) : (result s f n).items=wanted s.items f n := by
  change (walk (start s) f n).prior ++ (walk (start s) f n).todo = _
  rw [candidates,unvisited]; rfl
theorem all (s : Full) (f : Filter) (h : s.items.length≤n) : (result s f n).items=exhausted s.items f := by
  simp [survivors,wanted,exhausted,List.take_of_length_le h,List.drop_eq_nil_of_le h]
end Extract
end Linked

end Vive.Core.Reference.Library.Collection
