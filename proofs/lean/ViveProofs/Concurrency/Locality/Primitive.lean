-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Locality
import ViveProofs.Concurrency.Locality.Memory
import ViveProofs.Concurrency.Confluence.Primitive
import Vive.Core.Reference.Interleaving.ByteSteps

namespace ViveProofs.Concurrency.Locality
open Vive.Core Reference Interleaving FrameOccupancy.Composition
open Vive.Core.Reference.Locality

/-- Editable inputs also contribute to the readable footprint. -/
def footprint (q : CheckedProc) (s : Slots) (write : Bool) (r : ByteRegion) (i : Nat) :=
  ∃ j v, access q j write ∧ s[j]! = some (.byteView v) ∧ covers v r i

def Within (bounds : Bool → Addresses) (q : CheckedProc) (s : Slots) :=
  ∀ j write v, access q j write → s[j]! = some (.byteView v) → inside (covers v) (bounds write)

theorem Within.self : Within (footprint q s) q s :=
  fun j _ v h a _ _ b => ⟨j,v,h,a,b⟩

private theorem fields (shape : Shaped rs (.product ts) (.record vs))
    (light : ts.all fun t => inert (layout rs t)) : vs.foldr release m = m := by
  cases shape with
  | product size data =>
    induction ts generalizing vs with
    | nil => cases vs <;> first | rfl | contradiction
    | cons t ts ih =>
      cases vs with
      | nil => contradiction
      | cons v vs =>
        obtain ⟨head,others⟩ := Bool.and_eq_true_iff.mp light
        rw [List.foldr_cons,unused (data t v (by simp)) head]
        exact ih others (by simpa using size) (fun _ _ h => data _ _ (by simp [h]))

private theorem discard (shape : Shaped rs ty v) (light : discardable rs ty) : release v m = m := by
  cases shape <;> try contradiction
  case product xs vs size holds =>
    rw [release.eq_def]
    exact fields (.product size holds) light
  case choice tags ts vs tag active held =>
    rw [release.eq_def]
    change release (.word tag) (vs.foldr release m) = m
    rw [release.eq_def]
    exact fields held (List.all_eq_true.mp light _ (List.mem_of_getElem? active))
  all_goals rw [release.eq_def]

variable {policy : RunPolicy} {p : Checked} {q : CheckedProc} {s : Slots} {out : Effect} {b : Bool → Addresses}

private def step (policy : RunPolicy) (s : Slots) (op : Op) (out : Effect) (m n : Memory) :=
  runOp policy s m op = .ok {out with mem := n}

private theorem writes (dst : access q j true) (within : Within b q s)
    (ran : runOp policy s m (.byteStore j i x l) = .ok out) :
    Replays (b false) (b true) (step policy s (.byteStore j i x l) out) m out.mem := by
  have confined {m : Memory} {e : Effect} (raw : runOp policy s m (.byteStore j i x l) = .ok e) :
      Confined (b true) m e.mem := by
    obtain ⟨v,live,edits⟩ := observed_store raw
    exact edits.weaken (within _ _ _ dst (readByteView_iff.mp live))
  refine ⟨confined ran,?_⟩
  obtain ⟨v,a,w,view,index,value,_⟩ := RepeatedStores.store_frame ran
  intro u agree
  have put := RepeatedStores.checked_store (m:=u) (layout:=l) (policy:=policy) view index value
  rw [RepeatedStores.checked_store view index value] at ran
  cases ran
  exact ⟨_,put,confined put,by
    dsimp only
    split
    · rename_i ok
      exact agree.store (of_decide_eq_true ok).2.2
    · exact agree⟩

private theorem load (src : access q j false) (within : Within b q s)
    (ran : runOp policy s m (.byteLoad k j i l) = .ok out) (eq : agrees (b false) m n) :
    step policy s (.byteLoad k j i l) out n n := by
  obtain ⟨v,descriptor,more⟩ := Result.bind_ok ran
  obtain ⟨addr,index,_⟩ := Result.bind_ok more
  unfold step
  rw [EqualFields.checked_load descriptor index] at ran ⊢
  cases ran
  dsimp only
  split
  · rename_i ok
    rw [eq.word (within _ _ _ src (readByteView_iff.mp descriptor)) (of_decide_eq_true ok)]
  · rfl

private theorem equalViews (x : access q i false) (y : access q j false) (within : Within b q s)
    (eq : agrees (b false) m n) : equalViewValues s m i j = equalViewValues s n i j := by
  unfold equalViewValues
  cases first : liveAt s i <;> simp only [bind,Except.bind]
  rename_i v
  cases v
  case byteView =>
    cases second : readByteView s j <;> simp only [bind,Except.bind,second]
    rw [eq.sameBytes (within _ _ _ x (source_slot first)) (within _ _ _ y (readByteView_iff.mp second))]
  all_goals rfl

private theorem reads (allowed_ : allowed p q op) (within : Within b q s) (typed : Hosted.Stored p q s)
    (ran : runOp policy s m op = .ok out) (eq : agrees (b false) m n)
    (nonstore : ∀ i j x l, op ≠ .byteStore i j x l) : step policy s op out n n := by
  have independent (ok : Confluence.primitive op) : step policy s op out n n := by
    have none_ : Confluence.record s op = none := by
      cases op
      case byteStore => exact (nonstore _ _ _ _ rfl).elim
      all_goals rfl
    simpa [step,none_,Confluence.apply] using Confluence.transport ok ran n
  unfold allowed at allowed_
  split at allowed_
  · contradiction
  · exact load allowed_ within ran eq
  · exact (nonstore _ _ _ _ rfl).elim
  · obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp allowed_
    obtain ⟨v,value,done⟩ := Result.bind_ok ran
    cases done
    simp only [step,runOp,←equalViews x y within eq,value,bind,Except.bind,pure,Except.pure]
  · obtain ⟨v,live,done⟩ := Result.bind_ok ran
    cases done
    have inert_ := discard (m:=n) (typed _ _ (source_slot live)) allowed_
    simp only [step,runOp,live,bind,Except.bind,pure,Except.pure,inert_]
  · cases ran; rfl
  · exact independent (Bool.or_eq_true_iff.mpr (.inr rfl))
  · exact independent (Bool.or_eq_true_iff.mpr (.inl allowed_))

theorem operation (ok : allowed p q op) (within : Within b q s) (typed : Hosted.Stored p q s)
    (ran : runOp policy s m op = .ok out) :
    Replays (b false) (b true) (fun u v => runOp policy s u op = .ok {out with mem := v}) m out.mem := by
  by_cases write : ∃ i j x l, op = .byteStore i j x l
  · obtain ⟨i,j,x,l,rfl⟩ := write
    exact writes ok within ran
  · have same {n} (eq : agrees (b false) m n) := reads ok within typed ran eq
        (fun i j x l h => write ⟨i,j,x,l,h⟩)
    have mem : out.mem = m := congrArg Effect.mem (Except.ok.inj (ran.symm.trans (same fun _ _ _ => rfl)))
    rw [mem]
    exact .same (fun _ h => same h)

end ViveProofs.Concurrency.Locality
