-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Capacity.Model

/-! Compute the destination requested on each branch using natural
    arithmetic and explicit representability of both operands. -/
namespace Vive.Core.Reference.Library.Collection

namespace Capacity
open Laws
open Adapter (Diagram)
namespace Choose

def into (r : Input) : Route Scalar → Route Nat
  | .invalid => .invalid | .keep => .keep | .ask n => .ask (index r n)
def eval (r : Input) (t : RouteTree) := into r (t.eval (Question.test r))
@[simp] theorem select (r : Input) (q : Question) (l k : RouteTree) :
    eval r (.branch q l k) = if q.test r then eval r l else eval r k := by
  simp only [eval,Diagram.eval]; split <;> rfl
@[simp] theorem asked (r : Input) (v) : eval r (ask v)=.ask (index r v) := rfl
@[simp] theorem invalid_eq (r : Input) : eval r invalid=.invalid := rfl
@[simp] theorem keep_eq (r : Input) : eval r keep=.keep := rfl
theorem bigger_eq (r : Input) (f : Nat → Route Nat) (h : ∀ n, eval r (k n) = f (index r n)) :
    eval r (bigger a b k)=f (max (index r a) (index r b)) := by
  simp [bigger,h]
  split
  · rename_i q; rw [Nat.max_eq_right (Nat.le_of_lt q)]
  · rename_i q; rw [Nat.max_eq_left (Nat.le_of_not_gt q)]
theorem representable (r : Input) (a b : Scalar) :
    index r a ≤ index r (a+b) ↔ index r a+index r b≤top := by
  have x := (evaluate r a).toNat_lt
  have y := (evaluate r b).toNat_lt
  unfold index top; rw [evaluateAdd,UInt64.toNat_add]
  omega
theorem geometric_eq (r : Input) (n cap : Scalar) : eval r (geometric n cap)=.ask (growth (index r cap) (index r n)) := by
  unfold geometric
  have big (x) : eval r (bigger x n ask)=.ask (max (index r x) (index r n)) := bigger_eq r Route.ask (asked r)
  simp only [select,eq,le,atZero,decide_eq_true_eq,representable,big,asked]
  unfold growth WordVector.Capacity.growth
  by_cases z : index r cap=0
  · simp only [z,↓reduceIte]; rfl
  · simp only [z,↓reduceIte]
    by_cases h : index r cap+index r cap≤top
    · simp only [h,↓reduceIte]
      rw [Laws.add r (by unfold top at h; omega)]
    · simp [h]

def vectorPlan (exact_ : Bool) (cap n : Nat) : Route Nat :=
  if n≤top then if exact_ then .ask n else if cap<n then .ask (growth cap n) else .keep else .invalid
theorem vector_eq (r : Input) (a cap : Scalar) (e : Bool) :
    eval r (vector a cap e)=vectorPlan e (index r cap) (index r count+index r a) := by
  simp only [vector,needed,select,le,decide_eq_true_eq,representable,invalid_eq,vectorPlan]
  split
  · rename_i h
    have n : index r (count+a)=index r count+index r a := Laws.add r (by unfold top at h; omega)
    cases e <;> simp [n,geometric_eq]
  · rfl

def allowed (n : Nat) : Route Nat := if n≤maxBytes then .ask n else .invalid
theorem limit_eq (r : Input) : index r Construction.limit=maxBytes := rfl
theorem checked_eq (r : Input) (n : Scalar) : eval r (checked n)=allowed (index r n) := by
  unfold checked; split
  · rename_i h; subst n; rfl
  simp only [select,lt,le,limit_eq,decide_eq_true_eq,invalid_eq,asked,allowed]
  by_cases h : index r n≤maxBytes
  · rw [Construction.Text.plus h]; simp [h,Nat.not_lt_of_ge h]
  · simp [h,Nat.lt_of_not_ge h]
theorem lifted (r : Input) (v : Scalar) :
    eval r (.branch (.cmp .lt v 8) (ask 8) (checked v)) = allowed (max (index r v) 8) := by
  have eight : index r 8=8 := rfl
  simp only [select,lt,eight,decide_eq_true_eq,asked,checked_eq]
  split
  · rename_i h; rw [Nat.max_eq_right (Nat.le_of_lt h)]; rfl
  · rename_i h; rw [Nat.max_eq_left (Nat.le_of_not_gt h)]
def bytesPlan (exact_ : Bool) (cap need : Nat) : Route Nat :=
  if cap<need then allowed (expand true exact_ cap need) else .keep
theorem bytes_eq (r : Input) (a cap : Scalar) (exact_ : Bool)
    (h : index r count≤index r cap) (b : index r cap≤maxBytes) :
    eval r (bytes a cap exact_)=bytesPlan exact_ (index r cap) (index r count+index r a) := by
  have limit := limit_eq r
  have space : index r (cap-count) < index r a ↔ index r cap<index r count+index r a := by
    rw [Laws.sub r h]; omega
  have safe : index r a≤index r (Construction.limit-count) ↔ index r count+index r a≤maxBytes := by
    rw [Laws.sub r (by omega)]; omega
  have double := Laws.add (a:=cap) (b:=cap) r (by unfold maxBytes Construction.Text.max at b; omega)
  simp only [bytes,select,lt,le,decide_eq_true_eq,space,safe,invalid_eq,keep_eq,bytesPlan]
  split
  · split
    · rename_i fit
      have plus := Laws.add (a:=count) (b:=a) r (by unfold maxBytes Construction.Text.max at fit; omega)
      cases exact_
      · simp only [Bool.false_eq_true,↓reduceIte]
        rw [bigger_eq r (fun x => allowed (max x 8)) (lifted r),double,needed,plus]; rfl
      · simp [checked_eq,expand,needed,plus]
    · rename_i bad
      have big := covers true exact_ (index r cap) (index r count+index r a)
      unfold allowed; rw [if_neg (by omega)]
  · rfl

def shrunk (cap n : Nat) : Route Nat := if n<cap then .ask n else .keep
theorem lower (r : Input) (b : index r cap≤maxBytes) (v : Scalar) :
    eval r (.branch (.cmp .lt v cap) (checked v) keep)=shrunk (index r cap) (index r v) := by
  simp only [select,lt,decide_eq_true_eq,keep_eq,checked_eq,shrunk]
  split
  · unfold allowed; rw [if_pos (by omega)]
  · rfl
theorem shrink_eq (r : Input) (s : Style) (b : index r cap≤maxBytes) (n : Scalar) :
    eval r (shrink s cap n)=shrunk (index r cap) (max (index r count) (index r n)) := by
  unfold shrink
  have lo := bigger_eq (a:=count) (b:=n) r (shrunk (index r cap)) (lower r b)
  have yes := bigger_eq (a:=count) (b:=n) r allowed (checked_eq r)
  by_cases text : s=.text
  · simp only [text,↓reduceIte,select,lt,decide_eq_true_eq,keep_eq,yes]
    by_cases enough : max (index r count) (index r n)<index r cap
    · have valid : max (index r count) (index r n) ≤ maxBytes := by omega
      simp [show index r count<index r cap by omega,show index r n<index r cap by omega,shrunk,allowed,valid,enough]
    · simp only [shrunk,enough,↓reduceIte]; split
      · split <;> first | rfl | omega
      · rfl
  · rw [if_neg text]; exact lo
end Choose
end Capacity

end Vive.Core.Reference.Library.Collection
