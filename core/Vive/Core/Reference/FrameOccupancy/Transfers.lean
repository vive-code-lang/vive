-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Allocation
import Vive.Core.Reference.FrameOccupancy.Guard
import Vive.Core.Reference.FrameOccupancy.Operations

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition

theorem trivialWrite (seen : Matches rs args row s) (plain : disposable rs row[d]!)
    (fresh : ∀ a : Asset, a.slot v = 0) : Step s m ⟨ok,s.set! d v,m⟩ :=
  preserved fun a => a.replace ((omitted a (seen.slot d) plain).trans (fresh a).symm)

theorem clearMany (a : Asset) {xs : List Nat} {s : Slots} (empty : ∀ i ∈ xs, a.slot s[i]! = 0) :
    a.frame (moveArgs s xs) = a.frame s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [show moveArgs s (i::xs) = moveArgs (s.set! i none) xs from rfl, ih]
    · exact a.replace (empty _ (.head _))
    intro j member
    by_cases h : i = j
    · subst j
      simp only [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,↓reduceIte]
      split <;> rfl
    · simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,h] using empty _ (.tail _ member)

private theorem release_empty (seen : Matches rs args row s) (plain : safeOp rs row (.releaseEmpty src))
    (funds : Asset.capacity.frame s ≤ m.held)
    (raw : runOp policy s m (.releaseEmpty src) = .ok out) : Step s m out := by
  obtain ⟨v,read,more⟩ := Result.bind_ok raw
  simp only [safeOp] at plain
  split at plain <;> try contradiction
  all_goals
    rename_i t shape
    have typed := seen.value (shape := (row[src]!.kind.getD .value)) (.inr (by rw [shape]; rfl)) read
    rw [shape] at typed
    cases typed
    obtain ⟨⟨_,_⟩,values,done⟩ := Result.bind_ok more
    cases values
    dsimp only at done
    split at done <;> cases done
    · exact unchanged _ _
    apply release_space funds (source_slot read)
    intro a
  · rename_i xs n count items emptyCount
    rw [Asset.indexed,show a.frame xs = 0 from ?_,Nat.add_zero]
    apply weight.zero
    intro x hx
    have none := occupiedCells.empty (xs := xs) (by simpa [count] using emptyCount) x (Array.mem_toList.mp hx)
    rw [none];rfl
  · rename_i xs cap _ emptyCount
    have empty : xs = #[] := Array.size_eq_zero_iff.mp (by simpa using emptyCount)
    rw [Asset.buffer,empty];rfl

private theorem ensured (raw : action = Except.ok out) (h : Result.Ensures (Step s m) action) : Step s m out := by
  unfold Result.Ensures at h
  exact h _ raw

private theorem mapped (xs : List α) (f : α → Result β) (h : xs.toArray.mapM f = .ok vs) :
    vs.size = xs.length := by
  have size {xs ys : List _} (step : xs.mapM f = .ok ys) : ys.length = xs.length := by
    induction xs generalizing ys with
    | nil => cases step; rfl
    | cons x rest ih =>
      rw [List.mapM_cons] at step
      obtain ⟨_,_,next⟩ := Result.bind_ok step
      obtain ⟨_,tail,done⟩ := Result.bind_ok next
      cases done
      simp [ih tail]
  rw [Array.mapM_eq_mapM_toList,List.toList_toArray] at h
  cases ran : xs.mapM f <;> simp [ran,Functor.map,Except.map] at h
  subst vs
  simpa using size ran

theorem simple_balance (seen : Matches rs args row s) (guard : safeOp rs row op)
    (funds : Asset.capacity.frame s ≤ m.held) (raw : runOp policy s m op = .ok out)
    (known : simple d row op = some edges) : Step s m out := by
  cases op <;> try contradiction
  case fromWords d words =>
    exact new_owner (policy := policy) (initial := fun _ => words.toArray.mapM (readArg s)) seen guard (fun _ made => mapped words _ made) raw
  case alloc d n =>
    obtain ⟨n,_,done⟩ := Result.bind_ok raw
    exact new_owner seen guard (by intro vs eq; cases eq; simp) done
  case drop i =>
    obtain ⟨v,live,done⟩ := Result.bind_ok raw
    cases done
    exact drop_value funds (source_slot live)
  case releaseEmpty => exact release_empty seen guard funds raw
  case move src dst =>
    obtain ⟨v,read,done⟩ := Result.bind_ok raw
    cases done
    have old := source_slot read
    obtain ⟨apart,spare⟩ := Bool.and_eq_true_iff.mp guard
    exact preserved fun a => a.pair (inFrame old) (within seen spare) (bne_iff_ne.mp apart) (by
      simp [old,omitted a (seen.slot dst) spare])
  case endLoans ids =>
    cases raw
    exact preserved fun a => clearMany a (fun i hit => omitted a (seen.slot i) (List.all_eq_true.mp guard i hit))
  case store d =>
    obtain ⟨v,src,next⟩ := Result.bind_ok raw
    cases v <;> try contradiction
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> cases done
    · exact unchanged _ _
    · exact preserved fun a => a.replace (by simp [source_slot src,Array.set!_eq_setIfInBounds])
  case divmod q r _ _ =>
    obtain ⟨n,_,next⟩ := Result.bind_ok raw
    obtain ⟨d,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done <;> cases done
    · exact unchanged _ _
    obtain ⟨qFree,rFree⟩ := Bool.and_eq_true_iff.mp guard
    apply preserved
    intro a
    by_cases h : q = r
    · subst r
      simp only [Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds]
      rw [← Array.set!_eq_setIfInBounds]
      apply a.replace
      simp [omitted a (seen.slot q) qFree]
    · exact a.pair (within seen qFree) (within seen rFree) h (by
        simp [omitted a (seen.slot q) qFree,omitted a (seen.slot r) rFree])
  case openWindow w =>
    obtain ⟨d,_,_,_,_⟩ := w
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    split at done <;> cases done
    · exact trivialWrite seen guard (by simp)
    · exact unchanged _ _
  case byteStore =>
    obtain ⟨_,_,next⟩ := Result.bind_ok raw
    obtain ⟨_,_,next⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · cases done; exact unchanged _ _
    · obtain ⟨_,_,next⟩ := Result.bind_ok done
      obtain ⟨_,_,done⟩ := Result.bind_ok next
      cases done
      exact ⟨Nat.le_refl _,fun a => by cases a <;> rfl⟩
  case lendOctets d _ =>
    obtain ⟨⟨view,mem⟩,read,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨_,_,step⟩ := Result.bind_ok read
    have same : mem.owners = m.owners ∧ mem.held = m.held ∧ mem.released = m.released ∧ mem.hostReleased = m.hostReleased := by
      dsimp only at step
      split at step <;> try contradiction
      all_goals
        simp only [pure_bind] at step
        obtain ⟨_,_,endStep⟩ := Result.bind_ok step
        cases endStep
        exact ⟨rfl,rfl,rfl,rfl⟩
    have eq (a : Asset) := a.replace (s := s) (i := d) (v := some (.byteView view))
       (by rw [omitted a (seen.slot d) guard]; simp)
    exact ⟨by simp [same.1],fun a => by simp only [eq]; cases a <;> simp [Asset.held,Asset.released,same]⟩
  all_goals
    simp only [safeOp] at guard
    apply ensured raw
    simp only [runOp]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact unchanged _ _
      | exact trivialWrite seen guard (by simp)
      | split

end Vive.Core.Reference.Ownership
