-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Ordered.Affine
import ViveProofs.Renderer.Ordered.Evaluation

/-! Soundness of affine forms in the physical unsigned word frame. -/
namespace ViveProofs.ABI.Mapped.Bodies.Ordered
open Vive.Core.Native.MappedC.Bodies.Ordered
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Vars Space)
open Renderer.Workers (WordVal)
variable {vs : Vars} {forms : Forms} {s : Cells} {i : UInt64} {a : Affine}

def eval (i : UInt64) (a : Affine) := i*a.slope+a.offset
@[simp] theorem coordinate (i : UInt64) : eval i .coordinate = i := by simp [eval,Affine.coordinate]
@[simp] theorem literal (i n : UInt64) : eval i (.literal n) = n := by simp [eval,Affine.literal]
theorem add (i : UInt64) (a : Affine) (n : UInt64) : eval i (a.add n) = eval i a+n := (UInt64.add_assoc _ _ _).symm
theorem mul (i : UInt64) (a : Affine) (n : UInt64) : eval i (a.mul n) = eval i a*n := by
  simp [eval,Affine.mul,UInt64.add_mul,UInt64.mul_assoc]

theorem next (i d : UInt64) (a : Affine) : eval i (a.next d) = eval (i+d) a := by
  simp only [eval,Affine.next,Affine.add,UInt64.add_mul,UInt64.add_assoc]
  rw [UInt64.add_comm a.offset]

def Known (forms : Forms) (s : Cells) (i : UInt64) :=
  ∀ {v a}, (v,a) ∈ forms → s v = some (.word (eval i a))

theorem has {forms : List (Nat × α)} {v : Nat} (hit : forms.lookup v = some val) : (v,val) ∈ forms := by
  obtain ⟨ls,rs,rfl,_⟩ := List.lookup_eq_some_iff.mp hit
  simp

theorem Known.arg (known : Known forms s i) (hit : forms.arg x = some a) :
    Body.value s x = some (.word (eval i a)) := by
  cases x with
  | reg v => exact known (has hit)
  | lit n => cases Option.some.inj hit; simp [Body.value]

theorem Known.word (known : Known forms s i) (hit : forms.arg x = some a) :
    Body.word s x = some (eval i a) := by
  simp [Body.word,known.arg hit]

private theorem fetched (at_ : vs.id? p = some d) (ty : vs.type? d = some .word) (val : s d = some (.word v)) :
    WordVal (Body.values vs s) (.load (.outer p)) v := by
  simp [WordVal,Renderer.Eval,Vive.C.Scalar.Expr.eval,Body.values,
    Vive.C.Scalar.State.lookup,Vive.C.Scalar.State.enter,Body.Vars.address,at_,
    Body.physical,ty,val,Body.payload]

private theorem exact_literal {get : Vive.C.Scalar.Lookup} (hit : literal? e = some n) : WordVal get e n := by
  unfold literal? at hit
  split at hit
  · rename_i value
    split at hit <;> try contradiction
    rename_i fits
    cases Option.some.inj hit
    have same : (value.toNat.toUInt64.toNat : Int) = value := by
      simp [Nat.toUInt64,UInt64.toNat_ofNat]; omega
    have x := (Renderer.Ordered.WordInput.literal (get := get) value.toNat.toUInt64).2
    rw [Vive.C.Scalar.Ordered.Forward.word,same] at x
    exact x
  · contradiction

theorem Known.polynomial (known : Known forms s i) (hit : polynomial vs forms e = some a) :
    WordVal (Body.values vs s) e (eval i a) := by
  fun_induction Vive.Core.Native.MappedC.Bodies.Ordered.polynomial vs forms e generalizing a with
  | case1 p =>
    obtain ⟨k,pos,prop⟩ := Option.bind_eq_some.mp hit
    obtain ⟨_,good,rel⟩ := Option.bind_eq_some.mp prop
    have ty : vs.type? k = some .word := by simpa [guard] using good
    exact fetched pos ty (known (has rel))
  | case2 x y ih =>
    obtain ⟨b,left,more⟩ := Option.bind_eq_some.mp hit
    obtain ⟨n,right,form⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj form
    rw [mul]
    exact (Renderer.eval_binary .mul (ih left) (exact_literal right)).trans (Renderer.Words.mul _ _)
  | case3 x y ih =>
    obtain ⟨b,left,more⟩ := Option.bind_eq_some.mp hit
    obtain ⟨n,right,form⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj form
    rw [add]
    exact (Renderer.eval_binary .add (ih left) (exact_literal right)).trans (Renderer.Words.add _ _)
  | case4 x y ih =>
    obtain ⟨b,left,more⟩ := Option.bind_eq_some.mp hit
    obtain ⟨n,right,form⟩ := Option.bind_eq_some.mp more
    cases Option.some.inj form
    rw [add,UInt64.zero_sub,←UInt64.sub_eq_add_neg]
    exact (Renderer.eval_binary .sub (ih left) (exact_literal right)).trans (Renderer.Words.sub _ _)
  | case5 e h1 h2 h3 h4 =>
    rw [Vive.Core.Native.MappedC.Bodies.Ordered.polynomial.eq_5 _ _ _ h1 h2 h3 h4] at hit
    obtain ⟨n,num,rfl⟩ := Option.map_eq_some'.mp hit
    rw [literal]
    exact exact_literal num

theorem Known.term (known : Known forms s i) (hit : term vs forms e = some a) (space : Space) :
    e.eval space s vs = some (.word (eval i a)) := by
  unfold Vive.Core.Native.MappedC.Bodies.Ordered.term at hit
  split at hit
  · exact known.arg hit
  · have v := known.polynomial hit
    unfold WordVal Renderer.Eval at v
    simp [Body.Expr.eval,v,Renderer.intWord_nat]
  · contradiction

end ViveProofs.ABI.Mapped.Bodies.Ordered
