-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Work

/-! Binding the prepared signature establishes the
    exact lexical environment of its source parameter list.
    Reinterpreting its cells preserves the scope flags. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot)
open Discovery (width language)

def entered (f : Signature) (q : Snapshot old) := (PrivateInputs.parameters f q).2

theorem prepared_params {q : Snapshot old} (info : Input allowed q) (empty_ : q.locals = {})
    (slots : Discovery.HeaderSlots (width q) f) (sat : Satisfied q σ) :
    let z := entered f q
    Progress allowed q z ∧ Satisfied z σ ∧ Discovery.named z = Discovery.formals f := by
  obtain ⟨data,names,_⟩ := Discovery.started (lang := language q)
    ⟨rfl,info.bounds,info.headers,info.locals,by simp⟩ empty_ slots
  refine ⟨?_,?_,names⟩
  · have ls : Discovery.Locals (entered f q) := data.locals
    unfold entered at ls ⊢
    rw [Discovery.Conditional.active_formals f q empty_] at ls ⊢
    exact ⟨⟨info.bounds,info.headers,ls,info.edges,info.heads⟩,rfl,Nat.le_refl _,rfl,fun _ m => m,fun _ m => m,fun _ _ m => m⟩
  · unfold entered
    rw [Discovery.Conditional.active_formals f q empty_]
    exact sat

theorem params.table (p : params lang σ f v) :
    v.locals = Discovery.formals f σ ∧ v.procedures = (frame lang σ).procedures := by
  have hs : (Headers.read σ f).params.map Prod.fst = Group.labels f.params.toList := by
    simp [Headers.read,Group.labels,Function.comp_def]
  have decl : Group.Parameters (Group.initial (frame lang σ)) ((Headers.read σ f).params.map Prod.fst)
      (Headers.types (Headers.read σ f)) v := by rw [hs,Headers.read_types]; exact p
  rw [←Headers.read_lexical]
  exact Declarations.initial decl

private theorem equal {v w : World} (keys : Declarations.SameKeys v w) (l : w.locals = v.locals)
    (t : w.procedures = v.procedures) : w = v := by
  cases w; cases v; simp_all [Declarations.SameKeys]

theorem params.placed {z : PrivateInputs.Data} (p : params lang σ f v)
    (hs : language z = lang) (names : Discovery.named z = Discovery.formals f) : Places z σ v := by
  obtain ⟨a,b⟩ := p.table
  subst lang
  exact equal ⟨rfl,rfl,rfl⟩ ((congrFun names σ).trans a.symm) b.symm

theorem params.rebind {z : PrivateInputs.Data} (p : params lang σ f v)
    (hs : language z = lang) (names : Discovery.named z = Discovery.formals f) (τ) :
    params lang τ f (view z τ v) := by
  have arity : (Group.labels f.params.toList).length = (contract τ f).inputs.length := by
    simp [Group.labels,contract]
  obtain ⟨w,r,s⟩ := Declarations.relocate p (show Declarations.SameKeys (frame lang σ) (frame lang τ) from ⟨rfl,rfl,rfl⟩) arity
  have placed := params.placed r hs names
  have eq : view z τ w = view z τ v := equal s rfl rfl
  rw [←eq,placed]
  exact r

end ViveProofs.Inference.Bodies.Replacements
