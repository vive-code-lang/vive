-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Typing
import ViveProofs.Inference.Headers.Guarded.Answers

/-! Every ground typing derivation supplies compatible guarded
    equations. Consequently one source typing suffices for
    declaration-order independence at every input and result. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery

def Accepts (φ : Equation) (ρ : Family) := φ (fun f => f = ρ)

def Derives (s : Schema) (ρ : Family) (ns : Lexicon) (e : Expr) (marked : Bool) (ty : Ty) :=
  ∀ expected, Matches expected ρ ty → (expected = none → marked = true) →
    ∃ ref φ, Expression s ns e expected ref φ ∧ Accepts φ ρ ∧ (marked = true → ∃ a, ref = some a ∧ ρ a = ty)

theorem Derives.result (h : Derives s ρ ns e marked ty) (a : Address) (eq : ρ a = ty) :
    ∃ φ, Expression s ns e (some a) none φ ∧ Accepts φ ρ := by
  obtain ⟨r,φ,term,sat,_⟩ := h (some a) (by simpa [Matches] using eq) (by simp)
  cases r with
  | none => exact ⟨φ,term,sat⟩
  | some _ => exact ⟨φ,.erase term,sat⟩

theorem Derives.location (h : Derives s ρ ns e true ty) :
    ∃ a φ, Expression s ns e none (some a) φ ∧ Accepts φ ρ ∧ ρ a = ty := by
  obtain ⟨r,φ,term,sat,loc⟩ := h none (by simp [Matches]) (fun _ => rfl)
  obtain ⟨a,rfl,eq⟩ := loc rfl
  exact ⟨a,φ,term,sat,eq⟩

private theorem arguments {args : Array Expr} {marked : Nat → Bool}
    (each : ∀ i (b : i < args.size), Derives s ρ ns args[i] (marked i) (ρ (k,i))) :
    ∃ fs, Accepts (operands args.size fs) ρ ∧
      ∀ i (b : i < args.size), Expression s ns args[i] (some (k,i)) none (fs i) := by
  classical
  have ith (i : Nat) : ∃ φ, ∀ b : i < args.size, Expression s ns args[i] (some (k,i)) none φ ∧ Accepts φ ρ := by
    by_cases b : i < args.size
    · obtain ⟨φ,info⟩ := (each i b).result _ rfl
      exact ⟨φ,fun _ => info⟩
    · exact ⟨empty,fun ok => (b ok).elim⟩
  exact ⟨fun i => (ith i).choose,fun i b => ((ith i).choose_spec b).2,fun i b => ((ith i).choose_spec b).1⟩

theorem Has.derives (h : Has s (assignment s.plans ρ) (lookup ns ρ) e marked ty) (init : Respects s.plans ρ) :
    Derives s ρ ns e marked ty := by
  induction h with
  | name hit =>
    obtain ⟨a,seen,rfl⟩ := Option.map_eq_some.mp hit
    exact fun _ m _ => ⟨_,_,.name seen,by simpa [Accepts,Equation.holds] using m,fun _ => ⟨a,rfl,rfl⟩⟩
  | plain h =>
    intro _ m _
    refine ⟨_,_,.plain ⟨ρ,init,_,h⟩,?_,by simp⟩
    rintro _ rfl
    exact ⟨_,forgets.term h h,m⟩
  | project op normal _ selected src =>
    intro expected m required
    cases expected with
    | none => cases required rfl
    | some b =>
      obtain ⟨a,φ,term,sat,eq⟩ := src.location
      refine ⟨_,_,.project op normal term,⟨sat,?_⟩,by simp⟩
      rintro t forced _ eq' v has
      rw [←forced ρ rfl,eq,selected] at has
      rw [eq',m b rfl,Option.some.inj has]
  | @call t g args marked single ordinary row count _ ih =>
    obtain ⟨p,found,rfl⟩ := Option.map_eq_some.mp row
    have count_ : args.size = p.inputs.length := by simpa [ground] using count
    have each : ∀ i (b : i < args.size), Derives s ρ ns args[i] (marked i) (ρ (t.text,i)) := by
      intro i b
      simpa [ground] using ih i b
    obtain ⟨fs,sat,children⟩ := arguments each
    intro _ m _
    refine ⟨_,_,.call single ordinary found count_ children,⟨sat,?_⟩,fun _ => ⟨_,rfl,rfl⟩⟩
    rintro _ rfl
    exact m
  | erase _ ih =>
    intro expected m _
    obtain ⟨ref,φ,expr,sat,_⟩ := ih expected m (fun _ => rfl)
    exact ⟨ref,φ,expr,sat,by simp⟩

theorem Typed.derives (h : Typed s (assignment s.plans ρ) (ρ a) Γ xs) (init : Respects s.plans ρ)
    (same : Γ = lookup ns ρ) : ∃ φ, Body s a ns xs φ ∧ Accepts φ ρ := by
  induction h generalizing ns with
  | nil => exact ⟨_,.nil,True.intro⟩
  | plain h =>
    rw [same] at h
    refine ⟨_,.plain ⟨ρ,init,_,h⟩,?_⟩
    rintro _ rfl
    exact ⟨_,forgets.block h h⟩
  | ret v _ rest =>
    rw [same] at v
    obtain ⟨φ,e,sat⟩ := (v.derives init).result a rfl
    obtain ⟨ψ,tail,ok⟩ := rest same
    exact ⟨_,.ret e tail,sat,ok⟩
  | @alias Γ e ty xs t v _ rest =>
    rw [same] at v
    obtain ⟨b,φ,e,sat,eq⟩ := (v.derives init).location
    obtain ⟨ψ,tail,ok⟩ := rest (ns := bind ns t.text b) (by rw [lookup_bind,same,eq])
    exact ⟨_,.alias e tail,sat,ok⟩
  | @capture Γ e ty xs t v _ rest =>
    rw [same] at v
    obtain ⟨b,φ,e,sat,eq⟩ := (v.derives init).location
    obtain ⟨ψ,tail,ok⟩ := rest (ns := bind ns t.text b) (by rw [lookup_bind,same,eq])
    exact ⟨_,.capture e tail,sat,ok⟩

theorem WellTyped.equations (h : WellTyped s ds ρ) :
    ∃ eqs, Recognized s ds eqs ∧ Models s ds eqs ρ := by
  classical
  have each (d : Decl) : ∃ φ, d ∈ ds → Procedure s d φ ∧ Accepts φ ρ := by
    by_cases m : d ∈ ds
    · cases src : code d with
      | none => exact ⟨_,fun _ => ⟨.absent (.inl src),True.intro⟩⟩
      | some body =>
        cases known_ : s.plans d.name.text with
        | none => exact ⟨_,fun _ => ⟨.absent (.inr known_),True.intro⟩⟩
        | some p =>
          have typed := h.2 d m body (ground ρ d.name.text p) src (by simp [assignment,known_])
          obtain ⟨φ,term,sat⟩ := typed.derives h.1 (lookup_locals ..).symm
          exact ⟨φ,fun _ => ⟨.source src known_ term,sat⟩⟩
    · exact ⟨empty,fun ok => (m ok).elim⟩
  exact ⟨fun d => (each d).choose,fun d mem => ((each d).choose_spec mem).1,
    fun f => f = ρ,⟨fun _ eq => eq.symm ▸ h.1,fun d mem => ((each d).choose_spec mem).2⟩,rfl⟩

theorem typed_order (headers : LegalHeaders work env ext) (unique : UniqueNames work)
    (order : work.toList.Perm other.toList) (model : WellTyped (specification work env ts) (declarations work) ρ) :
    ∃ a b z y, prepare work env ext ts = .ok a ∧ prepare other env ext ts = .ok b ∧
      privateInputs (declarations work) a.problem = .ok () z ∧ privateInputs (declarations other) b.problem = .ok () y ∧
      readPosition z = readPosition y := by
  obtain ⟨_,shape,ok⟩ := model.equations
  exact infer_order headers unique order shape ⟨ρ,ok⟩

end ViveProofs.Inference.Headers.Guarded
