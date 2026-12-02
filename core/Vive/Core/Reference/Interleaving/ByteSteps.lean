-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Rights

namespace Vive.Core.Reference.Interleaving.Hosted

private theorem viewAt (read : readByteView slots i = .ok v) : slots[i]! = some (.byteView v) := by
  obtain ⟨x,slot,typed⟩ := Result.bind_ok read
  cases x <;> cases typed
  exact FrameOccupancy.Composition.source_slot slot

private theorem Watch.effect {k : Watch} {pc : Nat} (h : k.keeps q s)
    (site : q.code[pc]? = some (.step op y n)) (grant : grants p q op)
    (valid : Interleaving.valid m k.view) (raw : runOp policy s m op = .ok out) :
    k.guards m out.mem := by
  have ordinary : ∀ obj, op ≠ .object obj := by rintro _ rfl; contradiction
  have safe : ∀ i src edit target, op = .returnOctets i src edit → readByteView s i = .ok target →
      target.region ≠ k.view.region := by
    rintro i src edit target rfl seen
    exact (h i _ (viewAt seen)).2 (List.mem_filterMap.mpr ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? site),rfl⟩)
  by_cases store : ∃ i x y l, op = .byteStore i x y l
  · obtain ⟨i,_,_,_,rfl⟩ := store
    obtain ⟨v,seen,edits⟩ := observed_store raw
    have inside := (h i _ (viewAt seen)).1 grant
    exact ⟨edits.valid valid,fun pos missing => edits.outside _ _ (fun hit => missing (inside pos hit))⟩
  obtain ⟨backed,equal⟩ := Backing.unchanged raw ordinary (fun _ _ _ _ eq => store ⟨_,_,_,_,eq⟩) safe valid
  exact ⟨backed,fun _ _ => by rw [equal]⟩

private theorem at_window (ran : runOp policy s m (.openWindow win) = .ok out) :
    out.slots = s ∨ ∃ v u, s[win.source]! = some (.byteView v) ∧
      out.slots = s.set! win.dst (some (.byteView u)) ∧ (∀ r i, covers u r i → covers v r i) := by
  obtain ⟨dst,src,x,n,series⟩ := win
  obtain ⟨v,read,next⟩ := Result.bind_ok ran
  obtain ⟨_,_,next⟩ := Result.bind_ok next
  obtain ⟨first,_,done⟩ := Result.bind_ok next
  split at done <;> cases done
  · rename_i child found _
    cases first <;> try contradiction
    obtain ⟨region,lower,upper⟩ := ByteView.window_within found
    exact .inr ⟨v,child,viewAt read,rfl,by unfold covers; omega⟩
  · exact .inl rfl

private theorem Watch.update {k : Watch} (prior : k.keeps q s) (target : Nat)
    (edit : editable q.decl target → k.permits v) (fresh : target ∈ retires q → v.region ≠ k.view.region) :
    k.keeps q (s.set! target (some (.byteView v))) := by
  intro j y entered
  by_cases same : j = target
  · subst j
    by_cases inside : target < s.size
    · simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,inside] at entered
      subst y; exact ⟨edit,fresh⟩
    · simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside] using prior target y (by
        simpa [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside] using entered)
  · exact prior j y ((Ownership.set_other _ _ (Ne.symm same)).symm.trans entered)

private theorem Watch.primitive {k : Watch} (was : k.keeps q s) (valid : Interleaving.valid m k.view)
    (rights : grants p q op) (allowed : ∀ i, tracked q i → accepts p (retires q) i (.step op y n))
    (raw : runOp policy s m op = .ok out) : k.keeps q out.slots := by
  intro j v live
  by_cases sensitive : tracked q j
  rotate_left
  · simp [tracked,List.contains_iff_mem] at sensitive
    simp [sensitive.1,sensitive.2]
  have accept := allowed j sensitive
  unfold accepts at accept
  split at accept
  · rename_i dst src _ _ ins
    cases ins
    obtain ⟨x,fresh,row⟩ := Backing.loan raw
    have different : x.region ≠ k.view.region := by have := valid.1; omega
    rw [row] at live
    exact Watch.update was _ (fun _ _ hit => (different hit.1).elim) (fun _ => different) j v live
  · rename_i ids _ _ ins
    cases ins; cases raw
    change (moveArgs s ids)[j]! = _ at live
    rw [Ownership.move_at] at live
    split at live <;> first | contradiction | exact was j v live
  · rename_i win _ _ ins
    cases ins
    rcases at_window raw with same | ⟨parent,child,seen,write,within⟩
    · exact was j v (same ▸ live)
    rw [write] at live
    by_cases dst : win.dst = j
    · have privateView : win.dst ∉ retires q := by simpa [dst,List.contains_iff_mem] using accept
      have permitted (grant : editable q.decl win.dst) : k.permits child := by
        have source : editable q.decl win.source := by simpa [grants,grant] using rights
        exact fun i h => (was _ parent seen).1 source i (within _ _ h)
      exact Watch.update was _ permitted (fun h => (privateView h).elim) j v live
    · exact was j v ((Ownership.set_other _ _ dst).symm.trans live)
  · have same := Schedule.primitive_kept accept raw
    simp only [CallInventory.value_eq_join,same] at live
    exact was j v ((CallInventory.value_eq_join s j).trans live)

theorem Watch.ordinary {k : Watch} {pc : Nat} (ok : permissions p names) (here : Registered p names q)
    (site : q.code[pc]? = some (.step op y n)) (raw : runOp policy s m op = .ok out)
    (before : k.keeps q s) (valid : Interleaving.valid m k.view) :
    k.guards m out.mem ∧ k.keeps q out.slots ∧ SameSlots q s out.slots := by
  obtain ⟨grant,held⟩ := allowed (has_rights ok here) site
  exact ⟨Watch.effect before site grant valid raw,Watch.primitive before valid grant held raw,
    fun _ keep => Schedule.primitive_kept (site_kept (Bool.and_eq_true_iff.mp ok).1 here keep site) raw⟩

theorem Watch.provider {k : Watch} {r : Request p a} (receipt : Receipt driver r m host out next)
    (control : Control p names) (ok : permissions p names) (here : Registered p names a.frame.proc)
    (prior : k.keeps a.frame.proc a.frame.slots) (input : valid m k.view) :
    k.guards m out.mem ∧ Stable a.frame.proc a.frame.slots (r.resume out).frame.slots := by
  have member := ((control.body here).calls r.site (found r.found)).1
  have child : Registered p names r.callee := ⟨_,member,found r.found⟩
  have authority := (callRights ok here r.site r.found).1
  refine ⟨⟨receipt.confined.valid input,fun pos outside => receipt.confined.outside _ _ ?_⟩,
    stableCall ok here r.site r.found r.prepared ?_⟩
  · rintro ⟨j,i,s,v,formal,edit,atPos,read,hit⟩
    have room := (List.getElem?_eq_some_iff.mp formal).1
    have mutable : editable r.callee.decl j := by
      simp only [editable,Proc.slots,List.getElem?_append,if_pos room,formal,Option.any_some,edit,beq_self_eq_true]
    have allowed := authority (i,j) (List.mem_zipIdx_iff_getElem?.mpr atPos) mutable
    exact outside ((prior _ _ read).1 allowed pos hit)
  · intro i keep
    obtain ⟨bound,unchanged⟩ := at_native (Bool.and_eq_true_iff.mp ok).1 child r.native receipt.supplied keep
    have received : i < r.actual.size := by
      rw [r.typed.arity]
      by_cases h : i < r.callee.decl.args.length
      · exact h
      simp [Schedule.descriptor,List.getElem?_eq_none (Nat.le_of_not_gt h)] at keep
    rw [getElem!_pos out.slots i bound,getElem!_pos r.actual i received] at unchanged
    simp [bound,received,unchanged]

theorem SameSlots.entry (size : args.size = q.decl.args.length) : SameSlots q args (entrySlots q args) := by
  intro i known
  by_cases valid : i < args.size
  · rw [entrySlots,Array.getElem?_append_left valid]
  rw [size] at valid
  simp [Schedule.descriptor,List.getElem?_eq_none (Nat.le_of_not_gt valid)] at known

theorem scheduled_kept {pc : Nat} (known : permissions p names) (here : Registered p names q)
    (site : q.code[pc]? = some (.step op y n)) (effect : Provider.Observed op s tag next) :
    Stable q s next := by
  intro i sensitive
  cases effect <;> try rfl
  have apart : _ ≠ i := bne_iff_ne.mp (show (_ != i) = true from by
    rcases Bool.or_eq_true_iff.mp sensitive with tracked|descriptor
    · exact (allowed (has_rights known here) site).2 i tracked
    · exact site_kept (Bool.and_eq_true_iff.mp known).1 here descriptor site)
  simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne apart]

end Vive.Core.Reference.Interleaving.Hosted
