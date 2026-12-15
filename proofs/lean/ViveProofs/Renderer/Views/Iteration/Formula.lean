-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Iteration.Arithmetic
import ViveProofs.Renderer.Views.Ordinal.Operands

/-! The unsigned value loaded into a recurrence cell agrees
    modulo 2⁶⁴ with its affine expression in the source frame. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive Core Reference Native ViewC.Group Native.ViewC.Ordinal Native.ViewC.Iteration Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open Renderer.Views.Ordinal (Same number Describes)
open Workers (WordVal)
open Vive.Core.Native.ViewC.Group.Preheader (Term)
open C.Views.Preheader (local_)

def Knows (get : Native.ViewC.Iteration.Lookup) (entry : Slots) (lap : Nat) (s : Slots) :=
  ∀ {v lane}, get v = some lane → Same (Optimizer.Elision.values s v) (number lane entry lap)

theorem first : Knows ViewC.Iteration.unit s 0 s := by
  intro v x hit
  cases hit
  simp [number,Same]

theorem known {fields : Native.ViewC.Ordinal.Frame} (h : Describes fields entry i s) : Knows (fields.lookup ·) entry i s := fun hit => h.at_ hit

private theorem unaffected {get : C.Scalar.Lookup} {e : C.Scalar.Expr} (home : form? vars e = some t) :
    e.eval (local_ get value_) = e.eval get := by
  cases e <;> first | rfl | contradiction | skip
  case load p =>
    by_cases eq : p = .outer (.name "laps")
    · subst p
      cases home
    · simp [C.Scalar.Expr.eval,local_,eq]

private theorem disjoint (tag : ViewC.operator ir = some op) (shift : ViewC.shifted other = some op) : False := by
  cases other <;> cases shift <;> cases ir <;> contradiction

theorem args (h : Term f pc false (.binary op a b)) (tag : ViewC.operator ir = some op) :
    Term f pc false a ∧ Term f pc false b := by
  cases h with
  | pair _ x y => exact ⟨x,y⟩
  | shift eq _ _ => exact (disjoint tag eq).elim
  | div _ _ _ => cases ir <;> contradiction

theorem masking (h : Term f pc false (.binary op a (.binary .band b (.literal .int 63)))) (tag : ViewC.shifted ir = some op) :
    Term f pc false a ∧ Term f pc false b := by
  cases h with
  | pair eq _ _ => exact (disjoint eq tag).elim
  | shift _ x y => exact ⟨x,y⟩

private theorem lhs (h : Term f pc false (.binary op a b)) : Term f pc false a := by cases h <;> assumption

private theorem masked {get : C.Scalar.Lookup} (v : UInt64) : WordVal get (.literal .u64 v.toNat) v := eval_literal (word_range v)

include typed cur in
theorem computed {get : Native.ViewC.Iteration.Lookup} (known : Knows get entry lap s) (h : Computes f.worker.vars get e lane) (ok : Term f pc false e) :
    ∃ n, WordVal (C.Views.lookup f.worker.vars cs) e n ∧ Same n.toNat (number lane entry lap) := by
  induction h with
  | literal k => exact ⟨k,masked _,by simp [Same]⟩
  | var pos read =>
    obtain ⟨x,val,eq⟩ := Renderer.Views.Ordinal.observe typed cur (counts:=none) ok pos
    simp only [Optimizer.Elision.Form.eval_term] at eq
    refine ⟨x,?_,eq ▸ known read⟩
    unfold WordVal Eval
    rw [←unaffected (value_:=none) pos]
    exact val
  | add _ _ a b =>
    obtain ⟨x,left,ix⟩ := a (args ok (ir:=.add) rfl).1
    obtain ⟨y,right,iy⟩ := b (args ok (ir:=.add) rfl).2
    exact ⟨x+y,(eval_binary .add left right).trans (Words.add x y),by simpa using ix.add iy⟩
  | sub _ _ a b =>
    obtain ⟨x,left,ix⟩ := a (args ok (ir:=.sub) rfl).1
    obtain ⟨y,right,iy⟩ := b (args ok (ir:=.sub) rfl).2
    exact ⟨x-y,(eval_binary .sub left right).trans (Words.sub x y),by simpa [Int.sub_eq_add_neg] using ix.sub iy⟩
  | shift _ k a =>
    obtain ⟨x,left,ix⟩ := a (lhs ok)
    refine ⟨_,(eval_binary .shl left (Words.eval_masked (masked _))).trans (Words.shl x k),?_⟩
    rw [Renderer.Views.Ordinal.shift]
    simpa [Lane.scale] using ix.scale (power k)
  | left k _ a =>
    obtain ⟨x,left,ix⟩ := a (args ok (ir:=.mul) rfl).2
    exact ⟨k*x,(eval_binary .mul (masked _) left).trans (Words.mul k x),by simpa [Lane.scale] using ix.scale k⟩
  | right _ k a =>
    obtain ⟨x,left,ix⟩ := a (args ok (ir:=.mul) rfl).1
    exact ⟨x*k,(eval_binary .mul left (masked _)).trans (Words.mul x k),by rw [UInt64.mul_comm]; simpa [Lane.scale] using ix.scale k⟩

include typed cur in
theorem calculated {get : Native.ViewC.Iteration.Lookup} (known : Knows get entry lap s) (h : Calculates f.worker.vars get e value)
    (ok : Term f pc false e) : WordVal (C.Views.lookup f.worker.vars cs) e (evaluated entry lap value) := by
  induction h with
  | affine proof =>
    obtain ⟨x,h,eq⟩ := computed typed cur known proof ok
    rwa [equal eq] at h
  | pair tag _ _ l r =>
    obtain ⟨a,b⟩ := args ok tag
    exact (eval_binary _ (l a) (r b)).trans (applied tag _ _)
  | shift tag _ _ l r =>
    obtain ⟨a,b⟩ := masking ok tag
    exact shiftAction tag (l a) (r b)

end ViveProofs.Renderer.Views.Iteration
