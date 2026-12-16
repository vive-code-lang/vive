-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Transition.Storage
import Vive.Core.Reference.FrameOccupancy.Dense
import Vive.Core.Compaction

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

variable {resources : Resources}

private theorem Matches.cursorItems (seen : Matches rs args a s) (shape : a[i]! = .data (.cursor t))
    (read : readCompact s i = .ok (cap,c)) :
    (∀ v ∈ c.contents, Shaped rs (layout rs t) v) ∧ s[i]! = some (.compact cap c) := by
  obtain ⟨_,held,contents⟩ := Result.bind_ok read
  cases seen.data shape held
  cases contents
  exact ⟨by assumption,source_slot held⟩

theorem compact_open (seen : Matches rs args a s) (shape : a[i]! = .data (.buffer t)) (ne : i ≠ d)
    (raw : runOp policy s m (.compactOpen d i start) = .ok out) :
    Handled rs args s m out ⟨(a.set! i .vacant).set! d (.data (.cursor t)),
      if start = .lit 0 then none else some a⟩ (Room s d) := by
  obtain ⟨⟨cap,xs⟩,read,next⟩ := Result.bind_ok raw
  obtain ⟨items,held⟩ := seen.bufferItems shape read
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
  refine ⟨(seen.put i (f := .vacant) rfl).put d (Fact.stored (.cursor inside)),fun free => preserved fun key => ?_⟩
  exact key.pair (inFrame held) free.1 ne (by simp [held,free.2 key,Compaction.startAt_contents])

theorem compact_close (seen : Matches rs args a s) (shape : a[i]! = .data (.cursor t)) (ne : i ≠ d)
    (raw : runOp policy s m (.compactClose d i) = .ok out) :
    Handled rs args s m out ⟨(a.set! i .vacant).set! d (.data (.buffer t)),some a⟩ (Room s d) := by
  obtain ⟨⟨_,c⟩,read,next⟩ := Result.bind_ok raw
  obtain ⟨items,held⟩ := seen.cursorItems shape read
  dsimp only at next
  split at next
  · rename_i xs finished
    cases next
    have eq : xs.toList = c.contents := by
      unfold Compaction.close at finished
      split at finished <;> cases finished; simp [Compaction.finish]
    have typed : ∀ x ∈ xs, Shaped rs (layout rs t) x := by simpa [←eq] using items
    refine ⟨(seen.put i (f := .vacant) rfl).put d (Fact.stored (.buffer typed)),fun free => preserved fun key => ?_⟩
    exact key.pair (inFrame held) free.1 ne (by simp [held,free.2 key,eq])
  · cases next; exact .no seen

theorem compact_sound (seen : Matches rs args a s)
    (raw : runOp policy s m op = .ok out) (check : compact rs a op = some e) :
    Handled rs args s m out e := by
  cases op <;> try contradiction
  all_goals
    simp only [compact] at check
    split at check <;> try contradiction
    rename_i t shape
    split at check <;> cases check
    rename_i ok
  case compactOpen => exact (compact_open seen shape ok.1 raw).under (fun _ => room seen ok.2)
  case compactClose => exact (compact_close seen shape ok.1 raw).under (fun _ => room seen ok.2)
  all_goals
    obtain ⟨⟨cap,c⟩,read,next⟩ := Result.bind_ok raw
    first
    | obtain ⟨items,held⟩ := seen.cursorItems shape read
    | obtain ⟨_,_,same,items⟩ := seen.sharedCursor shape
      rw [read] at same
      cases same
    try dsimp only at next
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
      exact key.pair (inFrame held) (within seen ok.2) ok.1 (by
        have step := weight.perm key.value perm
        simp only [weight.cons] at step
        simp [held,omitted key (seen.slot _) ok.2]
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
      exact key.pair (inFrame held) (inFrame (source_slot source)) ok.1 (by
        have step := weight.perm key.value perm
        simp only [weight.cons] at step
        simp [held,source_slot source]; omega)
    · cases done;exact .no seen
  case compactLast =>
    split at next
    · rename_i last selected
      cases next
      have held : last ∈ c.contents := List.mem_append_left _ (Array.mem_toList.mpr (Array.mem_of_getElem? selected))
      obtain ⟨parent,live,cursor⟩ := Result.bind_ok read
      split at cursor <;> cases cursor
      rename_i state
      have loan := Fact.project (source_slot live ▸ seen.slot _) (.kept state selected)
        (.reference (items _ held))
      exact ⟨seen.put _ loan,fun _ => preserved fun key =>
        key.replace (by simp [omitted key (seen.slot _) ok])⟩
    · cases next; exact .no seen

end Vive.Core.Reference.FrameOccupancy.Composition
