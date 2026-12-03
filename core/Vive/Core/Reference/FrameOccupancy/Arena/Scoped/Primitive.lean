-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Views

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open FrameOccupancy.Composition (Matches)
open Linear (registers)

variable {s : Slots}

structure Change (tags : Tags) (m n : Memory) (before after exterior : Counts) : Prop where
  local_ : Local before after
  issued : ∃ next, Extends m tags n next ∧ Ledger next n (plus after exterior)

theorem Change.keep (h : Ledger tags m (plus f other)) (kept : Unchanged m n) (equal : f = g) :
    Change tags m n f g other := by
  subst g
  exact ⟨.same,_,.same kept.2.symm,h.keep kept (fun _ => rfl)⟩

theorem Change.extend (h : Change tags m n f g (plus side other)) :
    Change tags m n (plus f side) (plus g side) other :=
  ⟨h.local_.extend side,by simpa only [plus_assoc] using h.issued⟩

theorem Change.shift (h : Change tags m n f g other) (initial : Ledger tags m (plus f other)) :
    Shift f g other := by
  obtain ⟨_,_,after⟩ := h.issued
  exact h.local_.shift initial after

private theorem Ledger.destination (h : Ledger tags m (plus (count d s) other))
    (typed : OperationOK d row op) (seen : Matches rs args row s) (width : s.size = d.slots.length)
    (world : Valid rs tags m) (exterior : Backed other) (ran : runOp policy s m (.destination op) = .ok out) :
    Change tags m out.mem (count d s) (count d out.slots) other := by
  have inside {i} (hit : i ∈ registers d) : i < s.size := by
    rw [width]; exact List.mem_range.mp (List.mem_filter.mp hit).1
  cases op with
  | prepare dst _ =>
    obtain ⟨size,_,done⟩ := Result.bind_ok ran
    cases req : Reference.request policy m size.toNat with
    | mk ok mid =>
      have kept := unchanged_request req
      cases ok <;> simp only [req,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
        bind,Except.bind,pure,Except.pure,Except.ok.injEq] at done <;> subst out
      · exact .keep h kept rfl
      · have ready := h.keep (next := plus (count d s) other) kept (fun _ => rfl)
        have typed_ := world.keep kept
        have claim := putPool (id := mid.nextArena) typed.1 (inside typed.1.1) (spare seen typed.2)
        have rights := ready.prepare typed_ (claim.with other) size.toNat
        refine ⟨claim.local_ (by simp [Credit.borrow]),_,?_,rights⟩
        exact (Extends.same kept.2.symm).trans (.issue (Nat.le_succ _) _)
  | finish dst src =>
    obtain ⟨id,xs,open_,owner,quiet⟩ := h.closing exterior seen typed
    obtain ⟨_,arena,step⟩ := Result.bind_ok ran
    obtain ⟨_,read,got⟩ := Result.bind_ok arena
    rw [owner] at read
    cases read; cases got
    simp only [open_.read,pure,Except.pure,Except.ok.injEq] at step
    subst out
    rw [skip typed.2.2.2]
    have retire := dropPool typed.1 owner
    exact ⟨retire.fewer,tags,.same rfl,h.finish (cells_iff.mpr open_) quiet (retire.with other)⟩
  | claim ticket view _ =>
    obtain ⟨id,xs,lookup,root⟩ := typed.1.view seen h
    obtain ⟨_,arena,step⟩ := Result.bind_ok ran
    obtain ⟨_,read,got⟩ := Result.bind_ok arena
    rw [root] at read
    cases read; cases got
    obtain ⟨word,_,done⟩ := Result.bind_ok step
    simp only [lookup.read] at done
    split at done
    · rename_i cells_ pending
      cases done
      obtain ⟨⟨parent,_,dst,src,same⟩,empty⟩ := typed
      have claim := putTicket dst (inside dst.1) (spare seen empty) src root word
      have support := credit_exists parent.1 (view_credit parent root)
      rw [← same] at support
      exact ⟨claim.local_ (by intro p eq; cases Option.some.inj eq; exact .inr support), tags,.same rfl,
        h.claim (cells_iff.mpr lookup) pending (claim.with other)⟩
    · cases done; exact .keep h ⟨rfl,rfl⟩ rfl
  | fill _ tok _ | cancel _ tok =>
    have live : Linear.Present row tok := by first | exact typed.2 | exact typed.2.1
    obtain ⟨id,xs,lookup,token⟩ := typed.1.ticket seen h live
    obtain ⟨_,arena,step⟩ := Result.bind_ok ran
    obtain ⟨_,read,got⟩ := Result.bind_ok arena
    rw [token.parent] at read
    cases read; cases got
    obtain ⟨word,load,held⟩ := token.index
    obtain ⟨_,index,done⟩ := Result.bind_ok step
    have get {i} (h : s[i]! = some (.word word)) : readArg s (.reg i) = .ok word := by
      rw [CallInventory.value_eq_join] at h
      simp only [readArg,liveAt,h,bind,Except.bind,pure,Except.pure]
    rw [get load] at index
    cases index
    have release := dropTicket typed.1.2.2.1 typed.1.2.2.2.1 token.parent load
    have after (v : Option Value) := h.settle (cells_iff.mpr lookup) held v (release.with other)
    first
    | obtain ⟨v,_,put⟩ := Result.bind_ok done
      simp only [lookup.read,pure,Except.pure,Except.ok.injEq] at put
      subst out
      rw [skip typed.2.2]
      exact ⟨release.fewer,tags,.same rfl,after (some v)⟩
    | simp only [lookup.read,pure,Except.pure,Except.ok.injEq] at done
      subst out
      exact ⟨release.fewer,tags,.same rfl,after none⟩

theorem Ledger.primitive (h : Ledger tags m (plus (count d s) other))
    (typed : SafeOp p d row op) (seen : Matches rs args row s) (width : s.size = d.slots.length)
    (world : Valid rs tags m) (exterior : Backed other) (ran : runOp policy s m op = .ok out) :
    Change tags m out.mem (count d s) (count d out.slots) other := by
  unfold SafeOp at typed
  split at typed
  · exact h.destination typed seen width world exterior ran
  · cases ran
    obtain ⟨live,local_⟩ := h.endViews typed seen
    exact ⟨local_,tags,.same rfl,live⟩
  · obtain ⟨live,local_⟩ := h.borrow seen width typed ran
    exact ⟨local_,tags,.same (Arena.ordinary (by simp) ran).2.symm,live⟩
  · cases ran
  · refine .keep h (Arena.ordinary (by assumption) ran) (unchanged (fun i member => ?_))
    rw [CallInventory.value_eq_join,CallInventory.value_eq_join,Interleaving.Schedule.primitive_kept (typed i member) ran]

theorem scheduled (effect : Provider.Observed d op s ok slots) (typed : SafeOp p d row op) :
    count d s = count d slots := by
  unfold SafeOp at typed
  split at typed <;> try {solve | cases effect}
  exact unchanged (fun i h => by
    rw [CallInventory.value_eq_join,CallInventory.value_eq_join,Interleaving.Schedule.scheduled_kept (typed i h) effect])

end Vive.Core.Reference.Ownership.Arena.Scoped
