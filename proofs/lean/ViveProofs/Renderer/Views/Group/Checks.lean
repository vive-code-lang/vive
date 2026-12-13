-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Facts

/-! A window check compares one bound to length before
    subtracting it and checking the other. The emitted chain short-circuits in
    source argument order. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native
open C.Scalar (Expr Lookup)
open C.Views.Call (Window Site terms)
open Workers (WordVal)
variable {get : Lookup}

def Defined (get : Lookup) (es : List Expr) := ∀ e ∈ es, ∃ b, Renderer.Test get e b
def Clear (get : Lookup) (es : List Expr) := ∀ e ∈ es, Renderer.Test get e false

private theorem both (a : Renderer.Test get x left) (b : Renderer.Test get y right) :
    Renderer.Test get (.orElse x y) (left || right) := by
  unfold Renderer.Test at *
  rw [Expr.eval,a,b]
  cases left <;> cases right <;> rfl

private theorem false_iff (h : Renderer.Test get e b) : Renderer.Test get e false ↔ b = false := by
  unfold Renderer.Test
  rw [h]
  cases b <;> simp [C.Scalar.truth]

private theorem checks (ok : Defined get (terms e)) :
    ∃ b, Renderer.Test get e b ∧ (b = false ↔ Clear get (terms e)) := by
  fun_induction terms e with
  | case1 a b l r =>
    obtain ⟨x,evalX,hx⟩ := l (fun e h => ok e (List.mem_append_left _ h))
    obtain ⟨y,evalY,hy⟩ := r (fun e h => ok e (List.mem_append_right _ h))
    refine ⟨_,both evalX evalY,?_⟩
    rw [Bool.or_eq_false_iff,hx,hy]
    constructor
    · rintro ⟨p,q⟩ e h
      exact (List.mem_append.mp h).elim (p e) (q e)
    · exact fun test => ⟨fun e h => test e (List.mem_append_left _ h), fun e h => test e (List.mem_append_right _ h)⟩
  | case2 e other =>
    have eq : terms e = [e] := by rw [terms]; exact other
    rw [eq] at ok
    obtain ⟨b,eval⟩ := ok e (.head _)
    exact ⟨b,eval,by simp [Clear,eq,false_iff eval]⟩

theorem rejection {site : Site} (ok : Defined get site.tests) :
    ∃ b, site.rejected get = some b ∧ (b = false ↔ Clear get site.tests) := by
  cases seen : site.preflight with
  | none => exact ⟨false,by simp [Site.rejected,seen],by simp [Clear,Site.tests,seen]⟩
  | some pair =>
    obtain ⟨e,l⟩ := pair
    simp [Site.tests,seen] at ok
    obtain ⟨b,eval,iff⟩ := checks ok
    exact ⟨b,by simp [Site.rejected,seen,condition eval],by simpa [Site.tests,seen] using iff⟩

private theorem greater (lhs : WordVal get l x) (rhs : WordVal get r y) :
    Renderer.Test get (.binary .gt l r) (y.toNat < x.toNat) :=
  (eval_binary .gt lhs rhs).trans (Words.gt x y)

private theorem minus (lhs : WordVal get l x) (rhs : WordVal get r y) :
    WordVal get (.binary .sub l r) (x - y) := (eval_binary .sub lhs rhs).trans (Words.sub x y)

private theorem testBounds {size a b : Expr} (bound : WordVal get size len) (count : WordVal get a n) (first : WordVal get b i) :
    Defined get (Window.bounds size a b) ∧
    (Clear get (Window.bounds size a b) ↔ n.toNat ≤ len.toNat ∧ i.toNat ≤ len.toNat-n.toNat) := by
  have h := greater count bound
  have k := greater first (minus bound count)
  constructor
  · intro e hit
    simp only [Window.bounds,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact ⟨_,h⟩
    · exact ⟨_,k⟩
  · simp only [Clear,Window.bounds,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      false_iff h,false_iff k,decide_eq_false_iff_not,Nat.not_lt]
    constructor <;> rintro ⟨size,inside⟩ <;>
      simpa only [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr size)] using And.intro size inside

theorem testWindow {u : Window} (bound : WordVal get (.load (.outer (.field u.parent "len"))) len)
    (first : WordVal get u.start i) (count : WordVal get u.count n) :
    Defined get u.tests ∧ (Clear get u.tests ↔ n.toNat ≤ len.toNat ∧ i.toNat ≤ len.toNat-n.toNat) := by
  unfold Window.tests
  split
  · exact testBounds bound count first
  · obtain ⟨defined,check⟩ := testBounds bound first count
    exact ⟨defined,check.trans (by omega)⟩

end ViveProofs.Renderer.Views.Group
