-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Agreement
import ViveProofs.Scheduling.Workers.Roots
import ViveProofs.Scheduling.Scope.Windows

namespace ViveProofs.Scheduling.Scope.Windows
open Vive.Surface Vive.Surface.Concurrency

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

/-- Every lexical scope in the public frontend result is checked
    with the exact returned type environment and declaration. -/
theorem frontend_check {i : Nat} (ok : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) (body : checkedStatements f = some xs)
    (index : xs[i]? = some st) (at_ : Encloses group raw st) :
    ∃ mode plan, CheckedScope front.checked.types f (xs.extract 0 (cutoff st i group)) group raw mode plan := by
  have effects := Effects.frontend_effects ok
  have marked := scope_marked effects member body ⟨_,Array.mem_iff_getElem?.mpr ⟨i,index⟩,at_⟩
  obtain ⟨_,ran⟩ := Workers.validated_roots (Workers.frontend_validated ok)
  obtain ⟨plan,mode,_,_,scope_,_⟩ := queue_workers ran member marked body index at_ (effects.covered f member)
  exact ⟨mode,plan,scope_⟩

/-- For the parsed scope the frontend result proves the exact
    partition, canonical extent, accepted formals and worker operands. -/
theorem frontend_partition {i : Nat} (ok : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) (body : checkedStatements f = some xs)
    (index : xs[i]? = some st) (at_ : Encloses group raw st)
    (parsed : Parsed group raw plan) (found : partition? plan = some p) :
    Checked front.checked.types f (xs.extract 0 (cutoff st i group)) plan p := by
  obtain ⟨_,_,checked⟩ := frontend_check ok member body index at_
  have source := (scope_iff (path := f.path)).mpr checked.parsed
  have actual := (scope_iff (path := f.path)).mpr parsed
  cases Except.ok.inj (source.symm.trans actual)
  exact checked.windows p found

end ViveProofs.Scheduling.Scope.Windows
