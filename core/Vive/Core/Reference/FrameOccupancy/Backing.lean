-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Memory
import Vive.Core.Reference.ReleaseProof

namespace Vive.Core.Reference.Backing
open Interleaving (valid)

structure Unchanged (m n : Memory) (v : ByteView) : Prop where
  valid : Interleaving.valid n v
  same : n.regions[v.region]! = m.regions[v.region]!

private theorem issued (raw : runOp policy s m (.lendOctets i src) = .ok out) :
    ∃ data : ByteArray, out = ⟨true,s.set! i (some (.byteView ⟨m.regions.size,0,data.size⟩)),
      {m with regions := m.regions.push data}⟩ := by
  obtain ⟨⟨_,_⟩,read,done⟩ := Result.bind_ok raw
  cases done
  obtain ⟨_,_,step⟩ := Result.bind_ok read
  dsimp only at step
  split at step <;> try contradiction
  all_goals
    simp only [pure_bind] at step
    obtain ⟨data,_,done⟩ := Result.bind_ok step
    cases done
    exact ⟨data,rfl⟩

theorem loan (raw : runOp policy s m (.lendOctets i src) = .ok out) :
    ∃ view : ByteView, view.region = m.regions.size ∧ out.slots = s.set! i (some (.byteView view)) := by
  obtain ⟨data,rfl⟩ := issued raw
  exact ⟨_,rfl,rfl⟩

/-- The first free index is outside all earlier occupied regions. -/
theorem fresh (raw : runOp policy s m (.lendOctets i src) = .ok out)
    (bound : i < s.size) (allocated : !m.vacantRegions.contains m.regions.size) :
    ∃ view, out.slots[i]? = some (some (.byteView view)) ∧ view.region = m.regions.size ∧ valid out.mem view := by
  obtain ⟨data,rfl⟩ := issued raw
  refine ⟨⟨m.regions.size,0,data.size⟩,by simp [Array.set!_eq_setIfInBounds,bound],rfl,?_,?_,allocated⟩
  · simp
  · simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_push]

theorem window (parent : valid m view) (formed : view.window start count = some child) :
    valid m child := by
  obtain ⟨same,_,bounded⟩ := ByteView.window_within formed
  unfold valid at *
  rw [same]
  exact ⟨parent.1,Nat.le_trans bounded parent.2.1,parent.2.2⟩

theorem argument {j : Nat} (prepared : prepareCall s args windows = .ok (some (actual,parents)))
    (atArg : args[j]? = some i) (selected : actual[j]? = some (some (.byteView child)))
    (backed : ∀ parent, s[i]! = some (.byteView parent) → valid m parent) :
    valid m child := by
  obtain ⟨value,source,same,_,bounded⟩ := prepare_byte_view prepared atArg selected
  have parent := backed value source
  unfold valid at *
  rw [same]
  exact ⟨parent.1,Nat.le_trans bounded parent.2.1,parent.2.2⟩

private theorem push (before : valid m v) :
    Unchanged m {m with regions := m.regions.push data} v := by
  obtain ⟨inside,room,used⟩ := before
  have same : (m.regions.push data)[v.region]! = m.regions[v.region]! := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_push,show v.region ≠ m.regions.size by omega]
  exact ⟨⟨by simp; omega,by simpa only [same] using room,used⟩,same⟩

private theorem retain {r : Nat} {xs : Array ByteArray} (bound : r < xs.size) (other : r ≠ xs.size-1) :
    r < xs.pop.size ∧ xs.pop[r]! = xs[r]! := by
  have kept : r < xs.pop.size := by simp; omega
  exact ⟨kept,by rw [getElem!_pos xs.pop r kept,getElem!_pos xs r bound,Array.getElem_pop]⟩

/-- Removing vacant trailing regions never renumbers an occupied region. -/
private theorem trim {m : Memory} {first last : MProd (Array ByteArray) (Std.HashSet Nat)} {ticks : List Nat}
    {step : Nat → _ → Result (ForInStep (MProd (Array ByteArray) (Std.HashSet Nat)))}
    (work : (forIn ticks first step : Result _) = .ok last)
    (start : Unchanged m {m with regions := first.fst,vacantRegions := first.snd} v)
    (keep : ∀ i a b, Unchanged m {m with regions := a.fst,vacantRegions := a.snd} v → step i a = .ok b →
      match b with | .done c | .yield c => Unchanged m {m with regions := c.fst,vacantRegions := c.snd} v) :
    Unchanged m {m with regions := last.fst,vacantRegions := last.snd} v := by
  induction ticks generalizing first with
  | nil => cases work; exact start
  | cons i rest ih =>
    rw [List.forIn_cons] at work
    obtain ⟨b,moved,next⟩ := Result.bind_ok work
    have after := keep i _ _ start moved
    cases b with
    | done => cases next; exact after
    | yield => exact ih next after

private theorem endLoan (raw : returnOctets slots m i src edit = .ok (updated,n))
    (safe : ∀ target, readByteView slots i = .ok target → target.region ≠ view.region)
    (before : valid m view) : Unchanged m n view := by
  obtain ⟨target,read,rest⟩ := Result.bind_ok raw
  obtain ⟨v,_,rest⟩ := Result.bind_ok rest
  have diff := safe target read
  obtain ⟨bound,room,used⟩ := before
  cases edit <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure_bind] at rest
  case' true =>
    cases v <;> try contradiction
    simp only [pure_bind] at rest
  all_goals
    split at rest
    · rename_i endAt
      obtain ⟨⟨_,_⟩,progress,done⟩ := Result.bind_ok rest
      cases done
      rw [Std.Range.forIn_eq_forIn_range'] at progress
      refine trim (m := m) (v := view) progress ?_ ?_
      · obtain ⟨kept,same⟩ := retain bound (by have := beq_iff_eq.mp endAt; omega)
        exact ⟨⟨kept,by simpa only [same] using room,used⟩,same⟩
      intro tick ⟨xs,free⟩ b ⟨⟨bound,room,used⟩,original⟩ ran
      dsimp only at ran
      split at ran
      · cases ran; exact ⟨⟨bound,room,used⟩,original⟩
      rename_i vacant
      cases ran
      have apart : view.region ≠ xs.size-1 := by
        intro same
        change (!free.contains view.region) = true at used
        exact vacant (same ▸ used)
      obtain ⟨kept,same⟩ := retain bound apart
      refine ⟨⟨kept,by simpa only [same] using room,?_⟩,same.trans original⟩
      simpa [Std.HashSet.contains_erase,Ne.symm apart] using used
    · cases rest
      have same : (m.regions.set! target.region ByteArray.empty)[view.region]! = m.regions[view.region]! := by
        simp [Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,diff]
      refine ⟨⟨by simpa [Array.set!_eq_setIfInBounds] using bound,by simpa only [same] using room,?_⟩,same⟩
      simpa [Std.HashSet.contains_insert,diff] using used

private def stable (m : Memory) (out : Effect) := out.mem.regions = m.regions ∧ out.mem.vacantRegions = m.vacantRegions

private theorem ensured (raw : action = Except.ok out) (h : Result.Ensures (stable m) action) : stable m out := by
  unfold Result.Ensures at h; exact h _ raw

private def regular : Op → Bool
  | .object _ | .byteStore .. | .returnOctets .. | .lendOctets .. => false
  | _ => true

private theorem requested (policy : RunPolicy) (m : Memory) (n : Nat) :
    (Reference.request policy m n).2.regions = m.regions ∧
      (Reference.request policy m n).2.vacantRegions = m.vacantRegions := by
  unfold Reference.request; split <;> exact ⟨rfl,rfl⟩

private theorem untouched (raw : runOp policy s m op = .ok out) (other : regular op) : stable m out := by
  cases op <;> try contradiction
  case drop =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨_,checked⟩ := Destruction.inventory_exists v
    rw [Destruction.release_inventory checked]
    exact ⟨rfl,rfl⟩
  case host =>
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok raw
    cases done
    exact ⟨rfl,rfl⟩
  case' destination op => cases op
  all_goals
    apply ensured raw
    simp only [runOp,destinationOp,newOwner]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact ⟨rfl,rfl⟩
      | exact requested _ _ _
      | split

theorem unchanged (raw : runOp policy s m op = .ok out) (ordinary : ∀ obj, op ≠ .object obj)
    (noWrite : ∀ d i v l, op ≠ .byteStore d i v l)
    (safe : ∀ i src edit target, op = .returnOctets i src edit → readByteView s i = .ok target → target.region ≠ view.region)
    (before : valid m view) : Unchanged m out.mem view := by
  by_cases merely : regular op
  · obtain ⟨data,occupied⟩ := untouched raw merely
    exact ⟨by simpa only [valid,data,occupied] using before,by rw [data]⟩
  cases op <;> try exact (merely rfl).elim
  all_goals first
    | exact (ordinary _ rfl).elim
    | exact (noWrite _ _ _ _ rfl).elim
    | obtain ⟨_,rfl⟩ := issued raw; exact push before
    | obtain ⟨⟨_,_⟩,ended,done⟩ := Result.bind_ok raw
      cases done
      exact endLoan ended (fun target => safe _ _ _ target rfl) before

theorem kept (raw : runOp policy s m op = .ok out) (ordinary : ∀ obj, op ≠ .object obj)
    (safe : ∀ i src edit target, op = .returnOctets i src edit → readByteView s i = .ok target → target.region ≠ view.region)
    (before : valid m view) : valid out.mem view := by
  by_cases edited : ∃ d i v l, op = .byteStore d i v l
  · obtain ⟨_,_,_,_,rfl⟩ := edited
    obtain ⟨_,_,confined⟩ := Interleaving.observed_store raw
    exact confined.valid before
  exact (unchanged raw ordinary (fun _ _ _ _ eq => edited ⟨_,_,_,_,eq⟩) safe before).valid

end Vive.Core.Reference.Backing
