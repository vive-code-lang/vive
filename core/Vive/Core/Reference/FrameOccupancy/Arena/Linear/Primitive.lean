-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Cells

namespace Vive.Core.Reference.Ownership.Arena.Linear
open FrameOccupancy.Composition (Matches Fact source_slot)

variable {s : Slots} {stage : Stage}

private theorem Ledger.viewCost (h : Ledger stage m (plus (count d s) other))
    (hit : Kind d i .view) (k : Key) : localCount d s (current stage) k i = 0 := by
  cases cell : s[i]! with
  | none => simp [localCount,cell]
  | some v =>
    obtain ⟨_,_,rfl,held⟩ := h.view hit (by simp [cell])
    simp [localCount,hit.2,source_slot held,current,charge]

private theorem Ledger.borrow (h : Ledger stage m (plus (count d s) other))
    (seen : Matches rs args row s) (width : s.size = d.slots.length)
    (safe_ : SafeOp p names t d row (.borrow dst src path))
    (ran : runOp policy s m (.borrow dst src path) = .ok out) :
    Ledger stage out.mem (plus (count d out.slots) other) := by
  obtain ⟨v,read,done⟩ := Result.bind_ok ran
  cases done
  by_cases hit : dst ∈ registers d
  rotate_left
  · rw [skip hit]; exact h
  obtain ⟨kind,empty_,root,present⟩ := safe_ hit
  have room : dst < s.size := by rw [width]; exact List.mem_range.mp (List.mem_filter.mp hit).1
  have live := Fact.occupied (seen.slot src) present
  obtain ⟨_,base,more⟩ := Result.bind_ok read
  obtain ⟨_,value,resolve⟩ := Result.bind_ok base
  rw [empty_] at more
  cases more
  have named : ∃ id xs, stage = some (id,xs) ∧ v = .opaque "destinations" id := by
    cases indirect : path.indirect <;> simp only [indirect,Bool.false_eq_true,↓reduceIte] at root resolve
    · obtain ⟨id,xs,present,held⟩ := h.owner root live
      rw [held] at value; cases value; cases resolve; exact ⟨id,xs,present,rfl⟩
    · obtain ⟨id,xs,present,held⟩ := h.view root live
      rw [held] at value; cases value; cases resolve; exact ⟨id,xs,present,rfl⟩
  obtain ⟨id,xs,rfl,rfl⟩ := named
  refine h.keep ⟨rfl,rfl⟩ (fun k => ?_)
  have written := update hit room (some (.reference (.opaque "destinations" id))) (some id) k
  have zero := h.viewCost ⟨hit,kind⟩ k
  change localCount d s (some id) k dst = 0 at zero
  simp [kind,zero,charge] at written
  simp [plus,current,written]

private theorem Ledger.ended (h : Ledger stage m (plus (count d s) other))
    (views : ∀ j ∈ registers d, j ∈ xs → role d j = some .view) :
    Ledger stage m (plus (count d (moveArgs s xs)) other) := by
  apply h.keep ⟨rfl,rfl⟩
  intro k
  unfold plus count weight
  rw [List.map_congr_left (f := localCount d (moveArgs s xs) (current stage) k)
    (g := localCount d s (current stage) k) (by
      intro i member
      by_cases away : i ∈ xs
      · rw [h.viewCost ⟨member,views i member away⟩ k]
        simp [localCount,moveArgs_value,away]
      · simp [localCount,moveArgs_value,away])]

theorem scheduled (effect : Provider.Observed d op s ok slots) (safe_ : SafeOp p names t d row op) :
    count d slots = count d s := by
  unfold SafeOp at safe_
  split at safe_ <;> try {solve | cases effect}
  exact unchanged (fun i h => by
    rw [CallInventory.value_eq_join,CallInventory.value_eq_join,Interleaving.Schedule.scheduled_kept (safe_ i h) effect])

def Change (names : Std.HashSet String) (d : Proc) (stage : Stage) (m : Memory) (cost : Counts) :=
  ∃ next, Ledger next m cost ∧ (d.name ∉ names → current next = current stage)

private theorem stay (h : Ledger stage m cost) : Change names d stage m cost := ⟨_,h,fun _ => rfl⟩

theorem Ledger.present {id : Nat} (h : Ledger stage m count_) (hit : m.arenas[id]? = some xs) :
    stage = some (id,xs) := by
  rw [h.stores] at hit
  cases stage with
  | none => contradiction
  | some pair =>
    obtain ⟨j,ys⟩ := pair
    change (if id = j then some ys else none) = some xs at hit
    split at hit <;> simp_all

open Result in
private theorem Ledger.destination (t : Ty) (h : Ledger stage m (plus (count d s) other))
    (alone : d.name ∈ names → other = nothing) (seen : Matches rs args row s)
    (typed : OperationOK names d row op) (raw : runOp policy s m (.destination op) = .ok out) :
    Change names d stage out.mem (plus (count d out.slots) other) := by
  cases h.access alone seen typed t
  case prepare =>
    obtain ⟨n,_,done⟩ := Result.bind_ok raw
    cases req : Reference.request policy m n.toNat with
    | mk ok next =>
      have same := h.keep (t := plus (count d s) other) (unchanged_request req) (fun _ => rfl)
      cases ok <;> simp [req] at done <;> subst out
      · exact stay same
      · obtain ⟨mint,pool,spare⟩ := typed
        exact ⟨_,same.prepare pool (vacantSlot seen (spare _ pool.1 (by simp))).1
          (fun i m => spare.frame seen i m (by simp)) (alone mint) _,fun bad => (bad mint).elim⟩
  case' claim lookup root => skip
  case' finish lookup root _ => skip
  case' fill lookup token => have root := token.parent
  case' cancel lookup token => have root := token.parent
  all_goals
    have stage_ := h.present lookup.arena
    subst stage
    simp only [runOp,destinationOp,editArena,arena,pure_ok,ok_bind,root,lookup.read] at raw
  case claim =>
    obtain ⟨n,_,done⟩ := Result.bind_ok raw
    split at done
    · rename_i found
      cases done
      obtain ⟨_,_,ticket,vacant⟩ := typed
      obtain ⟨room,free⟩ := vacantSlot seen vacant
      exact ⟨_,h.claim ticket room free (claimVacant found),fun _ => rfl⟩
    · cases done
      exact stay h
  case finish =>
    cases raw
    obtain ⟨mint,_,_,spare,away⟩ := typed
    exact ⟨_,h.finish (spare.frame seen) away (alone mint) _,fun bad => (bad mint).elim⟩
  all_goals
    obtain ⟨word,load,held⟩ := token.index
    simp only [inline,readArg_word_iff.mpr load,ok_bind] at raw
  case fill =>
    obtain ⟨v,_,put⟩ := Result.bind_ok raw
    cases put
    rw [skip typed.2.2.2.2]
    exact ⟨_,h.settle typed.2.2.1 load held (some v),fun _ => rfl⟩
  case cancel =>
    cases raw
    exact ⟨_,h.settle typed.2.2.1 load held none,fun _ => rfl⟩

theorem Ledger.primitive (h : Ledger stage m (plus (count d s) other))
    (alone : d.name ∈ names → other = nothing) (seen : Matches rs args row s) (width : s.size = d.slots.length)
    (safe_ : SafeOp p names t d row op) (ran : runOp policy s m op = .ok out) :
    Change names d stage out.mem (plus (count d out.slots) other) := by
  unfold SafeOp at safe_
  split at safe_
  · exact h.destination t alone seen safe_.2 ran
  · cases ran; exact stay (h.ended safe_)
  · exact stay (h.borrow (p := p) (names := names) (t := t) seen width safe_ ran)
  · cases ran
  · have same := unchanged (s := out.slots) (t := s) (d := d) (fun i member => by
      rw [CallInventory.value_eq_join,CallInventory.value_eq_join,Interleaving.Schedule.primitive_kept (safe_ i member) ran])
    rw [same]
    exact stay (h.keep (Arena.ordinary (by assumption) ran) (fun _ => rfl))

end Vive.Core.Reference.Ownership.Arena.Linear
