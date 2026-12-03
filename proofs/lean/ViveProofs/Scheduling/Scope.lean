-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Authority
import ViveProofs.Scheduling.Scope.Windows.Frontend
import ViveProofs.Scheduling.Scope.Transfers
import ViveProofs.Scheduling.Scope.Usage

/-! S-TASK-001. Inference traverses each task scope in a function's
    statement tree. A successful scope has a parsed launch prefix,
    a payload variable for each child and a checked continuation.
    Await consumes a live lexical observation at its original loop
    depth. Continuing branches agree on the remaining observations.
    Each finite lexical path through the continuation consumes a
    permutation of exactly the distinct launch names. -/

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

open Vive.Surface.Elaboration ViveProofs.Parser

private theorem checkedBody (ok : Reads (Work.checkBody w) s () t)
    (body : w.function.body = .statements xs) : CheckedBlock xs := by
  unfold Work.checkBody at ok
  rw [body,reads_bind] at ok
  obtain ⟨_,_,ran,_⟩ := ok
  exact ⟨_,_,_,_,ran⟩

private theorem generated (ok : Reads (Work.generate w sig result) s row t)
    (body : w.function.body = .statements xs) : CheckedBlock xs := by
  unfold Work.generate at ok
  obtain ⟨_,_,_,rest⟩ := (reads_bind ..).mp ok
  obtain ⟨_,_,_,rest⟩ := (reads_bind ..).mp rest
  obtain ⟨_,_,body_,_⟩ := (reads_bind ..).mp rest
  exact checkedBody body_ body

theorem inferred (ok : Reads (Elaboration.infer w) s row t) (body : w.function.body = .statements xs) : CheckedBlock xs := by
  unfold Elaboration.infer at ok
  repeat' first
    | exact generated ok body
    | (rw [reads_bind] at ok; obtain ⟨_,_,_,ok⟩ := ok)
    | split at ok

/-- Every lexical task scope in a successfully inferred function has
    a derivation from its own authored block. This includes nested
    scopes, branches, loop bodies and pattern failures. -/
theorem inference_scope (ok : Reads (Elaboration.infer w) s row t)
    (body : w.function.body = .statements xs) (scope_ : Within xs group raw) :
    Admitted group raw :=
  scope_.admitted (inferred ok body)

private theorem from_inference (proof : Effects.Generation.InferredFrom f)
    (found : checkedStatements f = some xs) (member : Within xs group raw) : Admitted group raw := by
  obtain ⟨work,_,_,_,ran,decl,_,signature⟩ := proof
  unfold checkedStatements functionDecl at found
  rw [decl,signature] at found
  dsimp only at found
  split at found <;> cases found
  exact inference_scope ran (by assumption) member

/-- Every nested task scope of every function emitted by the
    preparation pass has a successful lexical inference derivation. -/
theorem prepared_scope (ok : checkPrepared units env ext pub = .ok m)
    (fn : f ∈ m.functions) (found : checkedStatements f = some xs) (member : Within xs group raw) :
    Admitted group raw :=
  from_inference ((Effects.Generation.check_prepared ok).1.seeded f fn).inferred found member

/-- Recover the lexical scope contract from the actual Surface
    frontend, including functions produced by specialization. -/
theorem frontend_scope (ok : Frontend.admit graph provider opts = .ok front)
    (fn : f ∈ front.checked.functions) (found : checkedStatements f = some xs) (member : Within xs group raw) :
    Admitted group raw :=
  from_inference ((Effects.frontend_effects ok).inferred fn) found member

/-- Every scope in the admitted module has distinct child observations.
    On each ordinary lexical path its continuation consumes every one
    exactly once, including paths leaving by return or loop transfer. -/
theorem frontend_once (ok : Frontend.admit graph provider opts = .ok front)
    (fn : f ∈ front.checked.functions) (found : checkedStatements f = some xs) (member : Within xs group raw) :
    ∃ plan, Parsed group raw plan ∧ Usage.ExactlyOnce plan :=
  Usage.in_scope (frontend_scope ok fn found member)

end ViveProofs.Scheduling.Scope
