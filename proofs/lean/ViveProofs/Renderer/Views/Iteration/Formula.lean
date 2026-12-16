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

open C.Scalar.Scoped (references)
variable {names : Homes} {env : C.Scalar.Lookup}

def Supplied (names : Homes) (env : C.Scalar.Lookup) (entry : Slots) (lap : Nat) (key : C.Scalar.Object) :=
  ∀ x, names key = some x → WordVal env (.load key) (projected x entry lap)

abbrev Inputs (names : Homes) (env : C.Scalar.Lookup) (entry : Slots) (lap : Nat) (e : C.Scalar.Expr) :=
  ∀ k ∈ references e, Supplied names env entry lap k

private theorem operands (h : Inputs names env entry lap (.binary op a b)) :
    Inputs names env entry lap a ∧ Inputs names env entry lap b :=
  List.forall_mem_append.mp h

private theorem loads (h : Term f pc false e) : ∀ k ∈ references e, Term f pc false (.load k) := by
  induction h with
  | laps yes => contradiction
  | slot hit distinct read => simpa [references] using Term.slot hit distinct read
  | extent hit read => simpa [references] using Term.extent hit read
  | _ => simp_all [references,List.forall_mem_append,-List.mem_append]

include typed cur in
theorem supplied {get : Native.ViewC.Iteration.Lookup} (known : Knows get entry lap s) (ok : Term f pc false (.load key)) :
    Supplied (homes f.worker.vars get) (C.Views.lookup f.worker.vars cs) entry lap key := by
  intro x hit
  obtain ⟨v,_,read⟩ := Option.bind_eq_some.mp hit
  obtain ⟨n,val,eq⟩ := Renderer.Views.Ordinal.observe typed cur (counts:=none) ok v.property
  simp only [Optimizer.Elision.Form.eval_term] at eq
  have same : Same n.toNat (number x entry lap) := eq ▸ known read
  rw [equal same] at val
  unfold WordVal Eval
  rw [←unaffected (value_:=none) v.property]
  exact val

private theorem masked {get : C.Scalar.Lookup} (v : UInt64) : WordVal get (.literal .u64 v.toNat) v := eval_literal (word_range v)

private theorem affine (h : Computes names e lane) (ok : Inputs names env entry lap e) :
    ∃ n, WordVal env e n ∧ Same n.toNat (number lane entry lap) := by
  induction h with
  | literal k => exact ⟨k,masked _,by simp [Same]⟩
  | var found => exact ⟨_,ok _ (.head _) _ found,congruent _⟩
  | add _ _ a b =>
    obtain ⟨x,left,ix⟩ := a (operands ok).1
    obtain ⟨y,right,iy⟩ := b (operands ok).2
    exact ⟨x+y,(eval_binary .add left right).trans (Words.add x y),by simpa using ix.add iy⟩
  | sub _ _ a b =>
    obtain ⟨x,left,ix⟩ := a (operands ok).1
    obtain ⟨y,right,iy⟩ := b (operands ok).2
    exact ⟨x-y,(eval_binary .sub left right).trans (Words.sub x y),by simpa [Int.sub_eq_add_neg] using ix.sub iy⟩
  | shift _ k a =>
    obtain ⟨x,left,ix⟩ := a (operands ok).1
    refine ⟨_,(eval_binary .shl left (Words.eval_masked (masked _))).trans (Words.shl x k),?_⟩
    rw [Renderer.Views.Ordinal.shift]
    simpa [Lane.scale] using ix.scale (power k)
  | left k _ a =>
    obtain ⟨x,left,ix⟩ := a (operands ok).2
    exact ⟨k*x,(eval_binary .mul (masked _) left).trans (Words.mul k x),by simpa [Lane.scale] using ix.scale k⟩
  | right _ k a =>
    obtain ⟨x,left,ix⟩ := a (operands ok).1
    exact ⟨x*k,(eval_binary .mul left (masked _)).trans (Words.mul x k),by rw [UInt64.mul_comm]; simpa [Lane.scale] using ix.scale k⟩

theorem evaluate (h : Calculates names e value) (ok : Inputs names env entry lap e) :
    WordVal env e (evaluated entry lap value) := by
  induction h with
  | affine proof =>
    obtain ⟨x,h,eq⟩ := affine proof ok
    rwa [equal eq] at h
  | pair tag _ _ l r =>
    exact (eval_binary _ (l (operands ok).1) (r (operands ok).2)).trans (applied tag _ _)
  | shift tag _ _ l r =>
    exact shiftAction tag (l (operands ok).1) (r (operands (operands ok).2).1)

include typed cur in
theorem computed {get : Native.ViewC.Iteration.Lookup} (known : Knows get entry lap s)
    (h : Computes (homes f.worker.vars get) e lane) (ok : Term f pc false e) :
    ∃ n, WordVal (C.Views.lookup f.worker.vars cs) e n ∧ Same n.toNat (number lane entry lap) :=
  affine h fun k hit => supplied typed cur known (loads ok k hit)

include typed cur in
theorem calculated {get : Native.ViewC.Iteration.Lookup} (known : Knows get entry lap s)
    (h : Calculates (homes f.worker.vars get) e value) (ok : Term f pc false e) :
    WordVal (C.Views.lookup f.worker.vars cs) e (evaluated entry lap value) :=
  evaluate h fun k hit => supplied typed cur known (loads ok k hit)

end ViveProofs.Renderer.Views.Iteration
