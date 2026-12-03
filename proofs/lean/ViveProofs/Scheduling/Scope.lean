-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration
import ViveProofs.Scheduling.Scope.Nested
import ViveProofs.Scheduling.Scope.Transfers

/-! S-TASK-001. Inference traverses each task scope in a function's
    statement tree. A successful scope has a parsed launch prefix,
    a payload variable for each child and a checked continuation.
    Await consumes a live lexical observation at its original loop
    depth. Continuing branches agree on the remaining observations.
    Returns and error propagation require that all are settled. -/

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

end ViveProofs.Scheduling.Scope
