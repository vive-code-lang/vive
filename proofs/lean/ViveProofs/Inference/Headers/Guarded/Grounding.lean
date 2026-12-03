-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Typing

/-! When the source equations determine each projection
    receiver and its type has the requested component, every
    model gives a ground typing of the resolved declarations. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery

def Equation.ready (m : Population) : Equation → Prop
  | .both x y => x.ready m ∧ y.ready m
  | .operands n xs => ∀ i < n, (xs i).ready m
  | .component s op a _ => ∃ ty t, Forces m a ty ∧ op.select s.env ty = some t
  | _ => True

def Grounded (s : Schema) (ds : Array Decl) (eqs : Equations) :=
  ∀ d ∈ ds, (eqs d).ready (Models s ds eqs)

theorem component_selected (h : (component s op a b).ready m) (used : component s op a b m) (sat : m ρ) :
    op.select s.env (ρ a) = some (ρ b) := by
  obtain ⟨ty,t,forced,select⟩ := h
  rw [forced ρ sat,select,used ty forced ρ sat t select]

theorem Expression.typed (h : Expression s ns e expected ref φ) (ready : φ.ready m) (law : φ m) (sat : m ρ) :
    ∃ ty, Has s (assignment s.plans ρ) (lookup ns ρ) e ref.isSome ty ∧ Matches expected ρ ty ∧ Matches ref ρ ty := by
  induction h with
  | name hit => exact ⟨_,.name (by simp [lookup,hit]),law ρ sat,by simp [Matches]⟩
  | plain h =>
    obtain ⟨_,_,_,witness⟩ := h
    obtain ⟨t,v,ok⟩ := law ρ sat
    exact ⟨t,.plain (clarifies.term witness v),ok,by simp [Matches]⟩
  | project op normal _ ih =>
    obtain ⟨ty,src,_,mapping⟩ := ih ready.1 law.1
    have select := component_selected ready.2 law.2 sat
    rw [mapping _ rfl] at select
    exact ⟨_,.project op normal src select,by simp [Matches],by simp [Matches]⟩
  | @call t p args fs expected single ordinary declared count _ ih =>
    let g := ground ρ t.text p
    have row : assignment s.plans ρ t.text = some g := by simp [g,assignment,declared]
    have arity : args.size = g.params.length := by simpa [g,ground] using count
    have each (i) (ok : i < args.size) :
        Has s (assignment s.plans ρ) (lookup ns ρ) args[i] false (g.params[i]'(arity ▸ ok)).2 := by
      obtain ⟨ty,term,pos,_⟩ := ih i ok (ready.1 i ok) (law.1 i ok)
      rw [←pos _ rfl] at term
      simpa [g,ground] using term
    exact ⟨g.result,.call (linked := fun _ => false) single ordinary row arity each,law.2 ρ sat,by simp [Matches,g,ground,output]⟩
  | erase _ ih =>
    obtain ⟨ty,src,ctx,_⟩ := ih ready law
    exact ⟨ty,.erase src,ctx,by simp [Matches]⟩

theorem Body.typed (h : Body s out ns xs φ) (ready : φ.ready m) (law : φ m) (sat : m ρ) :
    Typed s (assignment s.plans ρ) (ρ out) (lookup ns ρ) xs := by
  induction h with
  | nil => exact .nil
  | plain h =>
    obtain ⟨_,_,_,witness⟩ := h
    obtain ⟨_,b⟩ := law ρ sat
    exact .plain (clarifies.block witness b)
  | ret v _ ih =>
    obtain ⟨_,src,ret,_⟩ := v.typed ready.1 law.1 sat
    rw [←ret _ rfl] at src
    exact .ret src (ih ready.2 law.2)
  | alias v _ ih =>
    obtain ⟨_,src,_,pos⟩ := v.typed ready.1 law.1 sat
    have rest := ih ready.2 law.2
    rw [lookup_bind,pos _ rfl] at rest
    exact .alias src rest
  | capture v _ ih =>
    obtain ⟨_,src,_,pos⟩ := v.typed ready.1 law.1 sat
    have rest := ih ready.2 law.2
    rw [lookup_bind,pos _ rfl] at rest
    exact .capture src rest

theorem Grounded.typed (h : Grounded s ds eqs) (syntax_ : Recognized s ds eqs) (m : Models s ds eqs ρ) :
    WellTyped s ds ρ := by
  have all_ := closed s ds eqs
  refine ⟨all_.annotations ρ m,fun d mem xs sig src row => ?_⟩
  obtain ⟨p,at_,rfl⟩ := Option.map_eq_some.mp row
  have proc := syntax_ d mem
  have use_ := all_.bodies d mem
  have ready := h d mem
  generalize eqs d = φ at proc use_ ready
  cases proc with
  | absent miss => simp [src,at_] at miss
  | source seen found stmt =>
    cases Option.some.inj (seen.symm.trans src)
    cases Option.some.inj (found.symm.trans at_)
    rw [←lookup_locals]
    exact stmt.typed ready use_ m

end ViveProofs.Inference.Headers.Guarded
