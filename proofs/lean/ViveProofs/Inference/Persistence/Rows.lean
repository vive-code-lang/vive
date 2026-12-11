-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Bodies
import Vive.Surface.Elaboration.PrivateInputs
import ViveProofs.Effects.Generation.Headers
import ViveProofs.Inference.Persistence.Contract
import ViveProofs.Inference.Persistence.Statements

/-! A procedure begins body generation with its known return type.
    At finalization its signature has that same return type whenever
    the intervening stages retain the equations and the result slot. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Effects.Generation (Relates)
open ViveProofs.Parser (Reads reads_bind)

@[infer_steps] theorem checkContract_keeps (w : Work) (f) : Preserving (w.checkContract f) :=
  Effects.Generation.contract_reads known_keeps w f

@[infer_steps] theorem checkBody_keeps (w : Work) : Preserving w.checkBody := by
  unfold Work.checkBody
  retains_types

@[infer_steps] theorem generate_body_keeps (w : Work) (f t) : Preserving (w.generate f t) := by
  unfold Work.generate
  retains_types

@[infer_steps] theorem infer_keeps (w : Work) : Preserving (infer w) := by
  unfold infer
  retains_types

@[infer_steps] theorem privateInputs_keep (ds) : Preserving (privateInputs ds) := by
  unfold privateInputs PrivateInputs.install
  retains_types

@[infer_steps] theorem instanceArgument_keeps (req) : Preserving (Calls.instanceArgument req) := by
  unfold Calls.instanceArgument
  retains_types

private theorem list_fold (xs : List α) (action : β → α → Solve β) (h : ∀ b a, Preserving (action b a)) (b : β) :
    Preserving (xs.foldlM action b) := by
  simpa using Relates.array_fold xs.toArray action h b

@[infer_steps] theorem resolveMap_keeps (row : Inferred) (sites : SiteMap α) (slot : α → Var)
    (build : α → Ty → β) : Preserving (row.resolveMap sites slot build) := by
  unfold Inferred.resolveMap
  rw [Std.HashMap.foldM_eq_foldlM_toList]
  apply list_fold
  retains_types

@[infer_steps] theorem finish_keeps (row : Inferred) : Closing (Elaboration.finish row) := by
  unfold Elaboration.finish Inferred.resolveSites Inferred.resolveBindings resolveParameter
  retains_types

local macro "next_read " h:ident : tactic => `(tactic|
  first
    | (rw [reads_bind] at $h:ident; obtain ⟨_, _, _, $h:ident⟩ := $h:ident)
    | split at $h:ident)

theorem checkContract_result {w : Work} (ok : Reads (w.checkContract f) q t z) :
    (q.store.typeOf f.result).1 = some t := ((checkContract_iff ..).mp ⟨z, ok⟩).1

def signature (q : Problem) (w : Work) := q.signatures.get! w.decl.name.text

theorem generate_source {w : Work} (ok : Reads (w.generate f t) q row z) : row.work = w := by
  unfold Work.generate at ok
  repeat' first
    | (rw [ViveProofs.Parser.reads_pure] at ok; rw [← ok.1])
    | next_read ok
  rfl

theorem infer_entry (ok : Reads (infer w) q row z) :
    ∃ u result, Entry w (signature q w) (facts q) result ∧
      Reads (w.generate (signature q w) result) u row z := by
  unfold infer at ok
  obtain ⟨_, _, path, tail⟩ := (reads_bind ..).mp ok
  cases path
  obtain ⟨_, _, state, actions⟩ := (reads_bind ..).mp tail
  cases state
  obtain ⟨r, u, check, read⟩ := (reads_bind ..).mp actions
  have got := (checkContract_iff ..).mp ⟨u, check⟩
  exact ⟨u, r, got, read⟩

theorem infer_input (ok : Reads (infer w) q row z) :
    ∃ u result, (q.store.typeOf (signature q w).result).1 = some result ∧
      Reads (w.generate (signature q w) result) u row z :=
  let ⟨u, r, entry, body⟩ := infer_entry ok
  ⟨u, r, entry.1, body⟩

private theorem known_after (ok : Reads (known site i msg) q t z) : (z.store.typeOf i).1 = some t :=
  ((known_keeps ..).success ok).known (known_value ok)

theorem finish_slot (ok : Reads (Elaboration.finish row) q f z) :
    (z.store.typeOf (signature q row.work).result).1 = some f.result := by
  unfold Elaboration.finish at ok
  obtain ⟨_, _, path, tail⟩ := (reads_bind ..).mp ok
  cases path
  obtain ⟨_, _, get, read⟩ := (reads_bind ..).mp tail
  cases get
  repeat' first
    | (rw [reads_bind] at read
       obtain ⟨_, _, lookup, done_⟩ := read
       have value := known_after lookup
       cases done_
       exact value)
    | next_read read

theorem result_stable (ok : Reads (Elaboration.finish row) q f z)
    (initial : (q.store.typeOf (signature q row.work).result).1 = some t) : f.result = t :=
  Option.some.inj ((finish_slot ok).symm.trans (((finish_keeps row).success ok).known initial))

/-- The return contract read before the body is the one recorded in
    the final checked function, even after other bodies and instance
    requests add their own constraints. -/
theorem infer_finish_result (read : Reads (infer w) q row z) (retains : Retains z.store u.store)
    (slot : (signature u final.work).result = (signature q w).result)
    (emit : Reads (Elaboration.finish final) u f out) :
    ∃ start, Reads (w.generate (signature q w) f.result) start row z := by
  obtain ⟨start, result, known_, body⟩ := infer_input read
  have before := retains.known (((infer_keeps w).success read).known known_)
  rw [← slot] at before
  exact ⟨start, (result_stable emit before).symm ▸ body⟩

end ViveProofs.Inference.Persistence
