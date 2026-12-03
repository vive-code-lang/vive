-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Authority
import ViveProofs.Scheduling.Workers.Roots
import ViveProofs.Scheduling.Scope.Windows

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

open Effects (bodyView)
open Effects.Generation (ScopeIn LocalScope InBody)

private theorem lexical (h : Encloses group raw st) : ScopeIn st := by
  induction h with
  | here | task => exact .scope
  | under sub mem _ ih => exact .inside sub mem ih

/-- The actual emitted function carries spawn authority if it
    contains the given lexical scope, even deep in a branch. -/
theorem scope_marked (effects : Effects.CheckedEffects units pub m) (member : f ∈ m.functions)
    (body : checkedStatements f = some xs) (site : Within xs group raw) : f.effects.contains "spawn" := by
  obtain ⟨w,_,_,_,_,decl,_,signature⟩ := effects.inferred member
  have shape : f.decl.value = .function w.function := by rw [decl,signature]
  have local_ : LocalScope f := by
    refine ⟨w.function,shape,?_⟩
    unfold checkedStatements functionDecl at body
    rw [shape] at body
    dsimp only at body
    cases form : w.function.body <;> rw [form] at body <;> cases body
    obtain ⟨st,mem,scope_⟩ := site
    exact ⟨_,mem,lexical scope_⟩
  apply Array.contains_eq_true_of_mem
  exact (effects.authority f member).mpr ⟨_,.here,.inr ⟨f,member,rfl,.inl local_⟩⟩

/-- Inspect the exact checking stage of the public frontend.
    Its origin and worker maps agree with the returned function;
    the type environment is the one used to check the captures. -/
theorem frontend_check {i : Nat} (ok : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) (body : checkedStatements f = some xs)
    (index : xs[i]? = some st) (at_ : Encloses group raw st) :
    ∃ m g mode plan, Effects.Same m front.checked ∧ validate m = .ok () ∧ g ∈ m.functions ∧ bodyView g = bodyView f ∧
      CheckedScope m.types g (xs.extract 0 (cutoff st i group)) group raw mode plan := by
  have admit := Effects.ordinary_frontend ok (Effects.ordinary_of_member ok member)
  obtain ⟨m,checked,effects,shape⟩ := admit.validation
  obtain ⟨g,gm,eq,_⟩ := shape.member member
  have source : checkedStatements g = some xs := by
    change checkedStatements (bodyView g) = some xs
    rw [eq]
    exact body
  have marked := scope_marked effects gm source ⟨_,Array.mem_iff_getElem?.mpr ⟨i,index⟩,at_⟩
  obtain ⟨queue,ran⟩ := Workers.validated_roots checked
  obtain ⟨plan,mode,_,_,scope_,_⟩ := queue_workers ran gm marked source index at_ (effects.covered g gm)
  exact ⟨m,g,mode,plan,shape,checked,gm,eq,scope_⟩

private theorem sameWrites (origins : a.origins = b.origins) (name : Token) (block : Array Stmt) :
    changesExtent a name block = changesExtent b name block := by
  induction block using changesExtent.induct a name
  rename_i xs yes_ no_ loop_ task_ count_ pattern_ arm_
  rw [changesExtent.eq_def a,changesExtent.eq_def b]
  dsimp only
  congr 1
  funext ⟨st,hit⟩
  cases st <;> simp [origin,origins]
  case branch => rw [yes_ _ _ _ hit,no_ _ _ _ hit]
  case loop => exact loop_ _ _ hit
  case taskScope => exact task_ _ _ hit
  case count => rw [count_ _ _ _ hit]
  case patternBind => rw [pattern_ _ _ _ _ hit]
  case matchValue =>
    congr 1
    funext ⟨⟨_,_,_⟩,mem⟩
    dsimp only
    rw [arm_ _ _ _ hit _ _ _ mem]

private theorem extent_view : checkExtent types (bodyView f) setup p = checkExtent types f setup p := by
  have eq : ∀ t xs, changesExtent (bodyView f) t xs = changesExtent f t xs := sameWrites rfl
  unfold checkExtent
  simp only [eq]
  rfl

private theorem covered_view : Covered types (bodyView f) setup p ↔ Covered types f setup p := by
  constructor <;> intro h
  · exact ⟨h.root,h.joins,extent_view ▸ h.extent,h.parent⟩
  · exact ⟨h.root,h.joins,extent_view.symm ▸ h.extent,h.parent⟩

private theorem checked_view : Checked types (bodyView f) setup plan p ↔ Checked types f setup plan p := by
  constructor <;> intro h
  · exact ⟨h.layout,covered_view.mp h.edges,h.end_,h.params,h.workers⟩
  · exact ⟨h.layout,covered_view.mpr h.edges,h.end_,h.params,h.workers⟩

/-- Each mutable scope in the returned frontend module has the
    partition proof on the exact returned function's names, types
    and lexical binding identities. The environment is the one
    used during validation, before resident-input annotation. -/
theorem frontend_partition {i : Nat} (ok : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) (body : checkedStatements f = some xs)
    (index : xs[i]? = some st) (at_ : Encloses group raw st)
    (parsed : Parsed group raw plan) (found : partition? plan = some p) :
    ∃ m, Effects.Same m front.checked ∧ validate m = .ok () ∧
      Checked m.types f (xs.extract 0 (cutoff st i group)) plan p := by
  obtain ⟨m,g,_,got,same,validated,_,eq,checked⟩ := frontend_check ok member body index at_
  have source := (scope_iff (path := g.path)).mpr checked.parsed
  have actual := (scope_iff (path := g.path)).mpr parsed
  cases Except.ok.inj (source.symm.trans actual)
  have original := checked_view.mpr (checked.windows p found)
  rw [eq] at original
  exact ⟨m,same,validated,checked_view.mp original⟩

end ViveProofs.Scheduling.Scope.Windows
