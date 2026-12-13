-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Delegation

namespace Vive.Core.Reference.Interleaving.Hosted

private theorem viewAt (read : readByteView slots i = .ok v) : slots[i]! = some (.byteView v) := by
  obtain ⟨x,slot,typed⟩ := Result.bind_ok read
  cases x <;> cases typed
  exact FrameOccupancy.Composition.source_slot slot

def Stored (p : Checked) (q : CheckedProc) (s : Slots) :=
  ∀ (i : Nat) v, s[i]! = some v →
    FrameOccupancy.Composition.Shaped p.records (FrameOccupancy.Composition.layout p.records (Check.slotAt q.decl i).ty) v

private theorem Watch.effect {p : Checked} {k : Watch p.records} {pc : Nat} (h : k.keeps q s)
    (site : q.code[pc]? = some (.step op y n)) (grant : grants p q op) (typed : Stored p q s)
    (valid : Interleaving.valid m k.view) (raw : runOp policy s m op = .ok out) :
    k.guards m out.mem := by
  by_cases object : ∃ obj, op = .object obj
  · obtain ⟨obj,rfl⟩ := object
    by_cases write : ∃ d i src shape, obj = .write d i src shape
    · obtain ⟨d,i,src,shape,rfl⟩ := write
      simp only [grants,Bool.and_eq_true,beq_iff_eq] at grant
      obtain ⟨v,read,edits⟩ := Objects.written raw grant.2 (typed src)
      have permission := (h d v (viewAt read)).1 grant.1.1
      rw [grant.1.2] at permission
      exact ⟨edits.valid valid,fun pos missing => edits.outside _ _ (fun hit => missing (permission pos hit))⟩
    cases obj with
    | lend =>
      obtain ⟨backed,equal⟩ := Backing.lent_kept raw valid
      exact ⟨backed,fun _ _ => by rw [equal]⟩
    | restore root i =>
      have release : i ∈ retires q :=
        List.mem_filterMap.mpr ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? site),rfl⟩
      obtain ⟨backed,equal⟩ := Backing.restored_kept raw (fun _ seen => (h i _ (viewAt seen)).2 release) valid
      exact ⟨backed,fun _ _ => by rw [equal]⟩
    | _ =>
      rw [Objects.observed raw rfl rfl (fun d i src shape eq => write ⟨d,i,src,shape,eq⟩)]
      exact Watch.refl valid
  have ordinary : ∀ obj, op ≠ .object obj := fun obj eq => object ⟨obj,eq⟩
  have safe : ∀ i src edit target, op = .returnOctets i src edit → readByteView s i = .ok target →
      target.region ≠ k.view.region := by
    rintro i src edit target rfl seen
    exact (h i _ (viewAt seen)).2 (List.mem_filterMap.mpr ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? site),rfl⟩)
  by_cases store : ∃ i x y l, op = .byteStore i x y l
  · obtain ⟨i,_,_,_,rfl⟩ := store
    obtain ⟨v,seen,edits⟩ := observed_store raw
    simp only [grants,Bool.and_eq_true,beq_iff_eq] at grant
    have inside := (h i _ (viewAt seen)).1 grant.1
    rw [grant.2,Objects.bytes] at inside
    exact ⟨edits.valid valid,fun pos missing => edits.outside _ _ (fun hit => missing (inside pos hit))⟩
  obtain ⟨backed,equal⟩ := Backing.unchanged raw ordinary (fun _ _ _ _ eq => store ⟨_,_,_,_,eq⟩) safe valid
  exact ⟨backed,fun _ _ => by rw [equal]⟩

theorem window_effect (ran : runOp policy s m (.openWindow win) = .ok out) :
    (out.ok = false ∧ out.slots = s) ∨ ∃ v u, out.ok = true ∧ s[win.source]! = some (.byteView v) ∧
      out.slots = s.set! win.dst (some (.byteView u)) ∧ ByteOrigin.Within v u := by
  obtain ⟨dst,src,x,n,series⟩ := win
  obtain ⟨v,read,next⟩ := Result.bind_ok ran
  obtain ⟨_,_,next⟩ := Result.bind_ok next
  obtain ⟨first,_,done⟩ := Result.bind_ok next
  split at done <;> cases done
  · rename_i child found _
    cases first <;> try contradiction
    exact .inr ⟨v,child,rfl,viewAt read,rfl,ByteView.window_within found⟩
  · exact .inl ⟨rfl,rfl⟩

private theorem Watch.update {p : Checked} {k : Watch p.records} (prior : k.keeps q s) (target : Nat)
    (edit : editable q.decl target → k.permits (Objects.scale v (width p.records q.decl target))) (fresh : target ∈ retires q → v.region ≠ k.view.region) :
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

private theorem Watch.window {p : Checked} {k : Watch p.records} (was : k.keeps q s)
    (rights : (!editable q.decl dst ||
      (editable q.decl src && width p.records q.decl src == parentStride && width p.records q.decl dst == stride)) = true)
    (accept : (dst != j || !(retires q).contains j) = true)
    (parent : s[src]! = some (.byteView old))
    (within : ∀ r i, covers (Objects.scale child stride) r i → covers (Objects.scale old parentStride) r i)
    (live : (s.set! dst (some (.byteView child)))[j]! = some (.byteView v)) :
    (editable q.decl j → k.permits (Objects.scale v (width p.records q.decl j))) ∧
      (j ∈ retires q → v.region ≠ k.view.region) := by
  by_cases same : dst = j
  · have privateView : dst ∉ retires q := by simpa [same,List.contains_iff_mem] using accept
    have permitted (grant : editable q.decl dst) : k.permits (Objects.scale child (width p.records q.decl dst)) := by
      simp only [grant,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at rights
      have source := (was _ old parent).1 rights.1.1
      rw [rights.1.2] at source
      rw [rights.2]; exact fun i h => source i (within _ _ h)
    exact Watch.update was _ permitted (fun h => (privateView h).elim) j v live
  · exact was j v ((Ownership.set_other _ _ same).symm.trans live)

private theorem Watch.release {k : Watch rs} (was : k.keeps q s) (ids : List Nat) :
    k.keeps q (moveArgs s ids) := by
  intro j v live
  rw [moveArgs_value] at live
  split at live <;> first | contradiction | exact was j v live

private theorem Watch.primitive {p : Checked} {k : Watch p.records} (was : k.keeps q s) (valid : Interleaving.valid m k.view)
    (rights : grants p q op) (allowed : ∀ i, tracked q i → accepts p q.decl (retires q) i (.step op y n))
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
    have different : x.region ≠ k.view.region := by rw [fresh]; exact valid.fresh
    rw [row] at live
    exact Watch.update was _ (fun _ _ hit => (different hit.1).elim) (fun _ => different) j v live
  · rename_i dst src count elem _ _ ins
    cases ins
    obtain ⟨_,len,_,_,_,rfl⟩ := ElementLoan.lent raw
    let x : ByteView := ⟨m.regions.size,0,len⟩
    have fresh : x.region = .stored m.regions.size := rfl
    have different : x.region ≠ k.view.region := by rw [fresh]; exact valid.fresh
    change (s.set! dst (some (.byteView x)))[j]! = _ at live
    exact Watch.update (v := x) was dst (fun _ _ hit => (different hit.1).elim) (fun _ => different) j v live
  · rename_i ids _ _ ins
    cases ins; cases raw
    exact Watch.release was ids j v live
  · rename_i target _ _ ins
    cases ins
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    exact Watch.release was [target] j v live
  · rename_i target _ _ ins
    cases ins; cases raw
    exact Watch.release was [target] j v live
  · rename_i win _ _ ins
    cases ins
    rcases window_effect raw with ⟨_,same⟩ | ⟨parent,child,_,seen,write,within⟩
    · exact was j v (same ▸ live)
    rw [write] at live
    exact Watch.window was rights accept seen (by simpa using (fun r i h => covers.inside (r := r) (i := i) within h)) live
  · rename_i dst src _ _ ins
    cases ins
    by_cases same : dst = j
    · subst j
      have parent := Objects.reborrowed raw live
      have privateView : dst ∉ retires q := by simpa [List.contains_iff_mem] using accept
      refine ⟨fun edit => ?_,fun h => (privateView h).elim⟩
      simp only [grants,edit,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at rights
      rw [rights.2]
      exact (was _ _ parent).1 rights.1
    · obtain ⟨_,_,done⟩ := Result.bind_ok raw
      cases done
      exact was j v ((Ownership.set_other _ _ same).symm.trans live)
  · rename_i dst src _ _ repr _ _ ins
    cases ins
    rcases Objects.opened raw with same | ⟨parent,child,seen,write,within⟩
    · exact was j v (same ▸ live)
    rw [write] at live
    exact Watch.window was rights accept (viewAt seen) (by simpa using within) live
  · rename_i dst src _ pr _ _ ins
    cases ins
    obtain ⟨room,permission⟩ := Bool.and_eq_true_iff.mp rights
    rcases Objects.projected raw (of_decide_eq_true room) with same | ⟨parent,child,seen,write,within⟩
    · exact was j v (same ▸ live)
    rw [write] at live
    exact Watch.window was permission accept (viewAt seen) within live
  · rename_i eq; cases eq; cases raw
  · have same := Schedule.primitive_kept accept raw
    simp only [CallInventory.value_eq_join,same] at live
    exact was j v ((CallInventory.value_eq_join s j).trans live)

theorem Watch.ordinary {p : Checked} {k : Watch p.records} {pc : Nat} (ok : permissions p names) (here : Registered p names q)
    (site : q.code[pc]? = some (.step op y n)) (raw : runOp policy s m op = .ok out)
    (before : k.keeps q s) (valid : Interleaving.valid m k.view) (typed : Stored p q s) :
    k.guards m out.mem ∧ k.keeps q out.slots ∧ SameSlots q s out.slots := by
  obtain ⟨grant,held⟩ := allowed (has_rights ok here) site
  exact ⟨Watch.effect before site grant typed valid raw,Watch.primitive before valid grant held raw,
    fun _ keep => Schedule.primitive_kept (site_kept (Bool.and_eq_true_iff.mp ok).1 here keep site) raw⟩

theorem Watch.foreign {p : Checked} {k : Watch p.records} {pc : Nat}
    (ok : permissions p names) (here : Registered p names q)
    (site : q.code[pc]? = some (.step (.call name types xs ws) y n))
    (resolved : Machine.findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents)))
    (kept : SameSlots callee actual ret) (edits : Protected p.records callee actual m after)
    (prior : k.keeps q s) (input : valid m k.view) :
    k.guards m after ∧ k.returns q s (restoreArgs (moveArgs s xs) xs (restoreParents parents ret)) := by
  obtain ⟨valid,stable⟩ := edits k.view input
  have permitted := Watch.delegated prior (callRights ok here site resolved) prepared
  exact ⟨⟨valid,fun pos away => stable pos (fun hit => away (permitted pos hit))⟩,
    Watch.receive ok here site resolved prepared prior kept (by simp [native])⟩

theorem protectedCall (edits : Confined (Provider.writes q.decl args) m after) :
    Protected rs q args m after := by
  intro v backed
  refine ⟨edits.valid backed,fun pos outside => edits.outside _ _ ?_⟩
  rintro ⟨j,b,⟨slot,formal,edit,_,read⟩,hit⟩
  have room := (List.getElem?_eq_some_iff.mp formal).1
  have kind : q.decl.slots[j]? = some slot := by
    simp only [Proc.slots,List.getElem?_append,if_pos room,formal]
  have mutable : editable q.decl j := by simp [editable,kind,edit,Ty.isExclusiveView]
  have byte : width rs q.decl j = 1 := by simp [width,kind,edit]
  exact outside ⟨j,b,mutable,read,by rwa [byte,Objects.bytes]⟩

theorem Watch.provider {p : Checked} {k : Watch p.records} {r : Request p a} (receipt : Receipt driver r m host out next)
    (control : Control p names mode) (ok : permissions p names) (here : Registered p names a.frame.proc)
    (prior : k.keeps a.frame.proc a.frame.slots) (input : valid m k.view) :
    k.guards m out.mem ∧ k.returns a.frame.proc a.frame.slots (r.resume out).frame.slots := by
  have member := ((control.body here).calls r.site (found r.found)).1
  have child : Registered p names r.callee := ⟨_,member,found r.found⟩
  refine Watch.foreign ok here r.site r.found r.native r.prepared ?_ (protectedCall receipt.contract.edits.confined) prior input
  intro i keep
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
  · rw [entrySlots_arg valid]
  rw [size] at valid
  simp [Schedule.descriptor,List.getElem?_eq_none (Nat.le_of_not_gt valid)] at known

theorem scheduled_kept {pc : Nat} (known : permissions p names) (here : Registered p names q)
    (site : q.code[pc]? = some (.step op y n)) (effect : Provider.Observed q.decl op s tag next) :
    Stable q s next := by
  intro i sensitive
  have held : Schedule.preserves p q.decl i (.step op y n) := by
    rcases Bool.or_eq_true_iff.mp sensitive with tracked|descriptor
    · have ok := (allowed (has_rights known here) site).2 i tracked
      cases effect <;> exact ok
    · exact site_kept (Bool.and_eq_true_iff.mp known).1 here descriptor site
  exact Schedule.scheduled_kept held effect

end Vive.Core.Reference.Interleaving.Hosted
