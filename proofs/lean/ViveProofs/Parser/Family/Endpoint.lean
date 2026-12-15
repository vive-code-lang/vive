-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Range
import ViveProofs.Text.Cursor

/-! Property and grouped range bounds end in a source token before the
    terminal marker, including inside a nested expression. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

theorem element_closes {ts : Array Token} {i : Nat} {tail : List String} {j : Nat}
    (hit : Frame.elementEnd? ts i tail = some j) :
    i ≤ j ∧ ∃ t, ts[j]? = some t ∧ t.text ≠ "<eof>" := by
  rw [Frame.elementEnd?] at hit
  split at hit
  · rename_i live
    dsimp only at hit
    have more {next} (h : Frame.elementEnd? ts (i+1) next = some j) :
        i ≤ j ∧ ∃ t, ts[j]? = some t ∧ t.text ≠ "<eof>" := by
      obtain ⟨later,valid⟩ := element_closes h
      exact ⟨by omega,valid⟩
    have done (ok : ts[i].text ≠ "<eof>") (e : some i = some j) :
        i ≤ j ∧ ∃ t, ts[j]? = some t ∧ t.text ≠ "<eof>" := by
      cases e
      exact ⟨Nat.le_refl _,_,Array.getElem?_eq_getElem live,ok⟩
    split at hit
    all_goals repeat' first | exact more hit | contradiction | split at hit | exact done (by simp_all) hit
  · contradiction
termination_by ts.size-i

private theorem member {ts : Array Token} {line i j : Nat}
    (hit : Frame.Family.Range.memberEnd? ts line i = some j) :
    i ≤ j ∧ ∃ t, ts[j]? = some t ∧ t.text ≠ "<eof>" := by
  rw [Frame.Family.Range.memberEnd?] at hit
  split at hit <;> try contradiction
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i live valid
  let t := ts[i+1]
  change some ((Frame.Family.Range.memberEnd? ts t.line (i+2)).getD (i+1)) = some j at hit
  cases tail : Frame.Family.Range.memberEnd? ts t.line (i+2) with
  | some last =>
    simp only [tail,Option.getD_some,Option.some.injEq] at hit
    subst last
    obtain ⟨later,t⟩ := member tail
    exact ⟨by omega,t⟩
  | none =>
    simp only [tail,Option.getD_none,Option.some.injEq] at hit
    rw [←hit]
    refine ⟨by omega,t,Array.getElem?_eq_getElem live,?_⟩
    intro bad
    have key : (Vive.Identifier.valid t.text || t.text.front == '`' ||
      t.text.contains '{' || (ts[i].text == "::" && t.text == "*")) := (Bool.and_eq_true_iff.mp valid).2
    have no := (Text.contains_false "<eof>" '{').mpr (by decide : '{' ∉ "<eof>".toList)
    simp +decide [bad,no] at key
termination_by ts.size-i
decreasing_by omega

theorem extra_end {ts : Array Token} (h : Frame.Family.Range.extra? ts i = some n) :
    ∃ t, ts[i+n]? = some t ∧ t.text ≠ "<eof>" := by
  unfold Frame.Family.Range.extra? at h
  cases first : ts[i]? <;> simp only [first,bind,Option.bind] at h
  · contradiction
  rename_i head
  split at h
  · cases stop : Frame.elementEnd? ts (i+1) [")"] <;> simp only [stop] at h
    · contradiction
    obtain ⟨lo,t,hit,plain⟩ := element_closes stop
    cases h
    refine ⟨t,?_,plain⟩
    simpa only [Nat.add_sub_of_le (Nat.le_of_succ_le lo)] using hit
  cases stop : Frame.Family.Range.memberEnd? ts head.line (i+1) <;> simp only [stop] at h
  · split at h <;> try contradiction
    cases h
    refine ⟨head,first,?_⟩
    intro bad
    have no : (Frame.Family.operandCell "<eof>" || "<eof>".contains ':') = false := by
      rw [(Text.contains_false _ _).mpr (by decide : ':' ∉ "<eof>".toList)]
      decide +kernel
    simp_all
  · obtain ⟨lo,t,hit,plain⟩ := member stop
    cases h
    refine ⟨t,?_,plain⟩
    simpa only [Nat.add_sub_of_le (Nat.le_of_succ_le lo)] using hit
end ViveProofs.Parser.Family
