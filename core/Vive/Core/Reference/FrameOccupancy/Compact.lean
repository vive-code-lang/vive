-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Dense
import Vive.Core.Compaction

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

def compact (rs : List Record) (row : Facts) : Op → Option Edges
  | .compactOpen d i start => do
    let .data (.buffer t) := row[i]! | none
    if i ≠ d ∧ disposable rs row[d]! then
      return ⟨(row.set! i .vacant).set! d (.data (.cursor t)), if start = .lit 0 then none else some row⟩
    none
  | .compactClose d i => do
    let .data (.cursor t) := row[i]! | none
    if i ≠ d ∧ disposable rs row[d]! then
      return ⟨(row.set! i .vacant).set! d (.data (.buffer t)),some row⟩
    none
  | .compactNext i d | .compactNextBack i d => do
    let .data (.cursor t) := row[i]! | none
    if i ≠ d ∧ disposable rs row[d]! then return ⟨row.set! d (Fact.store (layout rs t)),some row⟩
    none
  | .compactKeep i d => do
    let .data (.cursor t) := row[i]! | none
    if i ≠ d ∧ row[d]!.fits (layout rs t) then return ⟨row.set! d .vacant,some row⟩
    none
  | .compactLast d i => do
    let .data (.cursor t) := row[i]! | none
    if disposable rs row[d]! then return ⟨row.set! d (.data (.reference t)),some row⟩
    none
  | _ => none

theorem compact_sound (seen : Matches rs args a s)
    (raw : runOp policy s m op = .ok out) (check : compact rs a op = some e) :
    Handled rs args s m out e := by
  cases op <;> try contradiction
  case compactOpen d i start =>
    simp only [compact] at check
    split at check <;> try contradiction
    rename_i t shape
    split at check <;> cases check
    rename_i valid
    obtain ⟨⟨cap,xs⟩,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,found,contents⟩ := Result.bind_ok read
    cases seen.value (shape := .buffer t) (.inr (by rw [shape];rfl)) found with
    | buffer items =>
      cases contents
      obtain ⟨n,pos,done⟩ := Result.bind_ok next
      dsimp only at done
      split at done
      · rename_i exceeds
        have nonzero : start ≠ .lit 0 := by rintro rfl; cases pos; simp at exceeds
        cases done
        simp only [if_neg nonzero]; exact .no seen
      cases done
      have inside : ∀ v ∈ (Compaction.startAt xs n.toNat).contents, Shaped rs (layout rs t) v := by
        simpa [Compaction.startAt_contents] using items
      refine ⟨(seen.put i (f := .vacant) rfl).put d (Fact.stored (.cursor inside)),fun _ => preserved fun key => ?_⟩
      exact key.pair (inFrame (source_slot found)) (within seen valid.2) valid.1 (by
        simp [source_slot found,omitted key (seen.slot d) valid.2,Compaction.startAt_contents])
  all_goals
    simp only [compact] at check
    split at check <;> try contradiction
    rename_i t shape
    split at check <;> cases check
    rename_i ok
    obtain ⟨⟨cap,c⟩,read,next⟩ := Result.bind_ok raw
    obtain ⟨_,found,contents⟩ := Result.bind_ok read
    cases seen.value (shape := .cursor t) (.inr (by rw [shape];rfl)) found
    rename_i items
    cases contents
    try dsimp only at next
  case compactClose =>
    split at next
    · rename_i xs finished
      cases next
      have eq : xs.toList = c.contents := by
        unfold Compaction.close at finished
        split at finished <;> cases finished; simp [Compaction.finish]
      have typed : ∀ x ∈ xs, Shaped rs (layout rs t) x := by simpa [←eq] using items
      refine ⟨(seen.put _ (f := .vacant) rfl).put _ (Fact.stored (.buffer typed)),fun _ => preserved fun key => ?_⟩
      exact key.pair (inFrame (source_slot found)) (within seen ok.2) ok.1 (by
        simp [source_slot found,omitted key (seen.slot _) ok.2,eq])
    · cases next; exact .no seen
  case compactNext | compactNextBack =>
    split at next
    · rename_i item after moved
      cases next
      have perm : (item :: after.contents).Perm c.contents := by
        first
        | exact Compaction.next_perm _ _ _ moved
        | rw [← (Compaction.nextBack_contents _ _ _ moved).1]; simpa using List.perm_append_comm (l₁ := [item]) (l₂ := after.contents)
      have all (v : Value) (hit : v ∈ item :: after.contents) := items v (perm.mem_iff.mp hit)
      have rest : ∀ x ∈ after.contents, Shaped rs (layout rs t) x := fun x h => all x (.tail _ h)
      refine ⟨(seen.update shape (.cursor rest)).put _ (Fact.stored (all _ (.head _))),fun _ => preserved fun key => ?_⟩
      exact key.pair (inFrame (source_slot found)) (within seen ok.2) ok.1 (by
        have step := weight.perm key.value perm
        simp only [weight.cons] at step
        simp [source_slot found,omitted key (seen.slot _) ok.2]
        omega)
    · cases next;exact .no seen
  case compactKeep =>
    obtain ⟨item,source,done⟩ := Result.bind_ok next
    have typed := seen.value ok.2 source
    split at done
    · rename_i updated kept
      cases done
      have perm := Compaction.keep_perm _ _ _ kept
      have data (x : Value) (hit : x ∈ updated.contents) : Shaped rs (layout rs t) x := by
        rcases List.mem_cons.mp (perm.mem_iff.mp hit) with rfl | earlier
        · exact typed
        · exact items _ earlier
      refine ⟨(seen.update shape (.cursor data)).put _ (f := .vacant) rfl,fun _ => preserved fun key => ?_⟩
      exact key.pair (inFrame (source_slot found)) (inFrame (source_slot source)) ok.1 (by
        have step := weight.perm key.value perm
        simp only [weight.cons] at step
        simp [source_slot found,source_slot source]; omega)
    · cases done;exact .no seen
  case compactLast =>
    split at next
    · rename_i last selected
      cases next
      have held : last ∈ c.contents := List.mem_append_left _ (Array.mem_toList.mpr (Array.mem_of_getElem? selected))
      exact ⟨seen.put _ (Fact.stored (.reference (items _ held))),fun _ => preserved fun key =>
        key.replace (by simp [omitted key (seen.slot _) ok])⟩
    · cases next; exact .no seen

end Vive.Core.Reference.FrameOccupancy.Composition
