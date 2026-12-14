-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Access
import Vive.Core.Reference.FrameOccupancy.Allocation
import Vive.Core.Reference.FrameOccupancy.Guard
import Vive.Core.Reference.FrameOccupancy.Transition
import Vive.Core.Reference.FrameOccupancy.Storage
import Vive.Core.Result.Lists

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition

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
      simp only [Slots.read_set,↓reduceIte]
      split <;> rfl
    · simpa only [Slots.set_other h] using empty _ (.tail _ member)

private theorem release_empty {resources : Resources} (seen : Matches rs args row s) (plain : safeOp rs row (.releaseEmpty src))
    (funds : Asset.capacity.frame s ≤ m.held)
    (raw : runOp policy s m (.releaseEmpty src) = .ok out) : Step s m out := by
  obtain ⟨v,read,more⟩ := Result.bind_ok raw
  dsimp only [safeOp] at plain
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

end Vive.Core.Reference.Ownership

namespace Vive.Core.Reference.FrameOccupancy.Composition
open Ownership

private theorem unchangedFrame {resources : Resources} {guard : Prop} (seen : Matches rs args a s) :
    Handled rs args s m ⟨ok,s,m⟩ ⟨a,some a⟩ guard := by
  cases ok
  · exact .no seen
  · exact ⟨seen,fun _ => unchanged _ _⟩

private theorem established [Resources] {guard : Prop} (raw : action = Except.ok out)
    (h : Result.Ensures (fun result => Handled rs args s m result edges guard) action) :
    Handled rs args s m out edges guard := by
  unfold Result.Ensures at h
  exact h _ raw

theorem simple_sound [Resources] (seen : Matches records args a s)
    (ran : runOp policy s mem op = .ok out) (known : simple d a op = some edges)
    (permits : ∀ w parent, op = .openWindow w → readByteView s w.source = .ok parent → Resources.admits parent.region
      := by intros; apply Resources.admits_all) :
    Handled records args s mem out edges (Ports records a s op ∧ Asset.capacity.frame s ≤ mem.held) := by
  cases op <;> try cases known
  case choice | protocol | bank => cases ran
  case fromWords dst xs =>
    exact (new_owner (policy := policy) (initial := fun _ => xs.toArray.mapM (readArg s))
      seen (fun _ made => by simpa using Result.mapM_size made) ran).under And.left
  case alloc dst n =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    exact (new_owner seen (by intro vs eq; cases eq; simp) done).under And.left
  case byteStore =>
    obtain ⟨_,_,_,view,idx,val,_⟩ := RepeatedStores.store_frame ran
    rw [RepeatedStores.checked_store view idx val] at ran
    cases ran
    split
    · rename_i pass
      rw [pass]
      exact ⟨seen,fun _ => ⟨Nat.le_refl _,fun x => by cases x <;> rfl⟩⟩
    · exact unchangedFrame seen
  case openWindow w =>
    obtain ⟨dst,src,first,n,series⟩ := w
    obtain ⟨v,held,next⟩ := Result.bind_ok ran
    obtain ⟨_,_,more⟩ := Result.bind_ok next
    obtain ⟨_,_,done⟩ := Result.bind_ok more
    split at done <;> cases done
    · rename_i child narrowed
      obtain ⟨_,_,formed⟩ := Option.bind_eq_some.mp narrowed
      refine ⟨seen.put dst ⟨_,rfl,?_⟩,fun ok => trivialWrite seen ok.1 (by simp)⟩
      rw [(ByteView.window_within formed).region]
      exact permits _ v rfl held
    · exact .no seen
  case releaseEmpty src =>
    refine ⟨?_,fun ok => release_empty seen ok.1 ok.2 ran⟩
    obtain ⟨v,_,next⟩ := Result.bind_ok ran
    cases v <;> try contradiction
    all_goals
      obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok next
      dsimp only at done
      split at done <;> cases done
      · exact ⟨_,rfl,seen⟩
      · exact seen.put src rfl
  case divmod q r _ den =>
    obtain ⟨n,_,next⟩ := Result.bind_ok ran
    obtain ⟨d,read,done⟩ := Result.bind_ok next
    dsimp only at done
    split at done
    · rename_i zero
      cases done
      refine ⟨⟨a,?_,seen⟩,fun _ => unchanged _ _⟩
      cases den
      · cases read; simp [zero]
      · rfl
    · cases done
      refine ⟨(seen.put q (f := (.data .word)) (v := some (.word (n/d))) (Fact.stored .word)).put r
        (Fact.stored .word),?_⟩
      rintro ⟨guard,_⟩
      obtain ⟨qFree,rFree⟩ := Bool.and_eq_true_iff.mp guard
      apply preserved
      intro a
      rw [a.replace (v := some (.word (n%d))) (by
        simp only [Slots.read_set]; split <;> simp [within seen qFree,omitted a (seen.slot r) rFree])]
      exact a.replace (by simp [omitted a (seen.slot q) qFree])
  case store dst _ _ =>
    obtain ⟨v,src,body⟩ := Result.bind_ok ran
    cases v <;> try cases body
    obtain ⟨_,_,read⟩ := Result.bind_ok body
    obtain ⟨_,_,done⟩ := Result.bind_ok read
    dsimp only at done
    split at done <;> cases done
    · exact .no seen
    · exact ⟨seen.put dst (Fact.stored .owner),fun _ =>
        preserved fun x => x.replace (by simp [source_slot src,Array.set!_eq_setIfInBounds])⟩
  case clear i =>
    cases ran
    exact ⟨seen.put i rfl,fun ok => preserved fun a => a.replace (ok.1 a)⟩
  case endLoans xs =>
    cases ran
    exact ⟨seen.clear xs,fun ok => preserved fun x =>
      clearMany x (fun i hit => omitted x (seen.slot i) (List.all_eq_true.mp ok.1 i hit))⟩
  case move src dst =>
    obtain ⟨v,read,done⟩ := Result.bind_ok ran
    cases done
    have old := source_slot read
    refine ⟨(seen.put src (f := .vacant) rfl).put dst (old ▸ seen.slot src),?_⟩
    rintro ⟨guard,_⟩
    exact preserved fun a => a.pair (inFrame old) guard.2.1 guard.1 (by simp [old,guard.2.2 a])
  case drop i =>
    obtain ⟨_,read,done⟩ := Result.bind_ok ran
    cases done
    exact ⟨seen.put i rfl,fun ok => drop_value ok.2 (source_slot read)⟩
  all_goals
    apply established ran
    simp only [runOp]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact ⟨seen.put _ (Fact.stored .word),fun ok => trivialWrite seen ok.1 (by simp)⟩
      | exact .no seen
      | exact unchangedFrame seen
      | split

end Vive.Core.Reference.FrameOccupancy.Composition
