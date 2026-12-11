-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Range

/-! Property and grouped range bounds end in a source token before the
    terminal marker, including inside a nested expression. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

private theorem closes {ts : Array Token} {line i : Nat} {tail : List String} {j : Nat}
    (hit : Frame.elementEnd? ts line i tail = some j) :
    i ≤ j ∧ ∃ t, ts[j]? = some t ∧ t.text ≠ "<eof>" := by
  rw [Frame.elementEnd?] at hit
  split at hit
  · rename_i live
    dsimp only at hit
    split at hit <;> try contradiction
    have more {next} (h : Frame.elementEnd? ts line (i+1) next = some j) :
        i ≤ j ∧ ∃ t, ts[j]? = some t ∧ t.text ≠ "<eof>" := by
      obtain ⟨later,valid⟩ := closes h
      exact ⟨by omega,valid⟩
    have done (ok : ts[i].text ≠ "<eof>") (e : some i = some j) :
        i ≤ j ∧ ∃ t, ts[j]? = some t ∧ t.text ≠ "<eof>" := by
      cases e
      exact ⟨Nat.le_refl _,_,Array.getElem?_eq_getElem live,ok⟩
    split at hit
    all_goals repeat' first | exact more hit | contradiction | split at hit | exact done (by simp_all) hit
  · contradiction
termination_by ts.size-i

theorem extra_end {ts : Array Token} (h : Frame.Family.Range.extra? ts i = some n) :
    ∃ t, ts[i+n]? = some t ∧ t.text ≠ "<eof>" := by
  unfold Frame.Family.Range.extra? at h
  cases first : ts[i]? <;> simp only [first,bind,Option.bind] at h
  · contradiction
  rename_i head
  split at h
  · cases stop : Frame.elementEnd? ts head.line (i+1) [")"] <;> simp only [stop] at h
    · contradiction
    obtain ⟨lo,t,hit,plain⟩ := closes stop
    cases h
    refine ⟨t,?_,plain⟩
    simpa only [Nat.add_sub_of_le (Nat.le_of_succ_le lo)] using hit
  split at h
  · cases h
    refine ⟨head,first,?_⟩
    intro bad
    have no : Frame.Family.pathCell "<eof>" = false := by decide +kernel
    simp_all
  cases dot : ts[i+1]? <;> simp only [dot] at h
  · contradiction
  simp only [guard] at h
  split at h <;> try contradiction
  cases key : ts[i+2]? <;> simp only [key] at h
  · contradiction
  split at h <;> try contradiction
  cases h
  refine ⟨_,key,?_⟩
  intro bad
  have no : Vive.Identifier.valid "<eof>" = false := by decide +kernel
  simp_all
end ViveProofs.Parser.Family
