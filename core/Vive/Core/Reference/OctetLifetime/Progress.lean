-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Transfer

namespace Vive.Core.Reference.OctetLifetime
open Counts
open Interleaving.Hosted (SameSlots)
variable {p : Checked} {q : CheckedProc} {i root : Nat} {s : Slots} {m : Memory}
variable {before after : List Nat} {out : Effect} {base : Counts}

structure Progress (base : Counts) (q : CheckedProc) (prior : Slots) (after : List Nat) (out : Effect) : Prop where
  inputs : SameSlots q prior out.slots
  bindings : Holds q out.slots after
  storage : Inventory base out.mem (locals q out.slots after)

private theorem lend (width : s.size = q.decl.slots.length) (held : Holds q s before) (initial : Inventory base m (locals q s before))
    (unique : after.Nodup) (start : entering q before after i root)
    (same : Same q before s out.slots) (at_ : s[root]! = some parent) (payload : Snapshot q i parent data)
    (v : ByteView) (fresh : v.region = .stored m.regions.size) (zero : v.start = 0)
    (len : data.size = (physical q i v).length)
    (eq : out = ⟨true,s.set! i (some (.byteView v)),{m with regions := m.regions.push data}⟩) :
    Progress base q s after out := by
  obtain ⟨bound,distinct,src,added,keep⟩ := start
  subst out
  let t := s.set! i (some (.byteView v))
  have selected : t[i]! = some (.byteView v) := by
    simp [t,Array.set!_eq_setIfInBounds,show i < s.size by omega,CallInventory.value_eq_join]
  have loan : Lent q t i v parent data :=
    ⟨selected,by rw [src,show t[root]! = s[root]! from Ownership.set_other _ _ distinct];exact at_,payload,zero,len,⟨_,fresh⟩⟩
  change Same q before s t at same
  refine ⟨same.input,?_,?_⟩
  · apply Holds.put _ loan
    rw [←keep]
    exact held.transfer same
  · change Inventory base {m with regions := m.regions.push data} (locals q t after)
    rw [apart unique added,selected,←keep,same.locals]
    simpa [claim,fresh,ByteRegion.stored?,←len] using initial.push data

/-- The raw return selects an outstanding materialization of its
    actual source. Its final bytes have the same initialized extent. -/
def Recovered (q : CheckedProc) (s : Slots) (m : Memory) (i : Nat) (edit : Bool) (out : Effect) :=
  ∃ v parent original bytes value, Lent q s i v parent original ∧ (store m).held v.region = some bytes ∧
    bytes.size = original.size ∧ Restoration bytes edit parent value ∧ Contents parent original ∧
    out.slots = s.set! (source q i) (some value) ∧ Reclaimed m out.mem v.region

private theorem live (here : s[i]! = some v) : liveAt s i = .ok v := by
  simp only [liveAt,←CallInventory.value_eq_join,here]

theorem recovered (octets : elements? q i = none) (same : source q i = root) (held : Holds q s before) (unique : before.Nodup)
    (on : i ∈ before) (initial : Inventory base m (locals q s before))
    (ran : runOp policy s m (.returnOctets i root edit) = .ok out) : Recovered q s m i edit out := by
  obtain ⟨v,parent,original,lent⟩ := held i on
  obtain ⟨data,read,eq⟩ := lent.backed initial unique on
  obtain ⟨⟨value,n⟩,returned,done⟩ := Result.bind_ok ran
  cases done
  have loan : readByteView s i = .ok v := by simp [readByteView,live lent.descriptor,bind,Except.bind,pure,Except.pure]
  change (store m).held v.region = some data at read
  obtain ⟨storage,retired⟩ := returned_exact initial.packed read loan (same ▸ live lent.source) returned
  exact ⟨v,parent,original,data,value,lent,read,eq.trans lent.length.symm,storage,by simpa [Snapshot,octets] using lent.snapshot,by rw [same],retired⟩

/-- The updated array or buffer is decoded from the complete region
    before retirement. Read-only loans leave the original slots alone. -/
def RecoveredElements (q : CheckedProc) (s : Slots) (m : Memory) (i : Nat) (count : LoanExtent) (elem : Ty)
    (edit : Bool) (out : Effect) :=
  ∃ v parent original data, Lent q s i v parent original ∧ (store m).held v.region = some data ∧
      data.size = original.size ∧ Reclaimed m out.mem v.region ∧
      (if edit then ∃ item, ElementLoan.restore count elem data parent = some item ∧
        out.slots = s.set! (source q i) (some item) else out.slots = s)

theorem recoveredElements (same : source q i = root) (held : Holds q s before) (unique : before.Nodup)
    (on : i ∈ before) (initial : Inventory base m (locals q s before))
    (ran : runOp policy s m (.object (.restore root i count elem edit)) = .ok out) :
    RecoveredElements q s m i count elem edit out := by
  obtain ⟨v,parent,original,lent⟩ := held i on
  obtain ⟨data,read,eq⟩ := lent.backed initial unique on
  change (store m).held v.region = some data at read
  obtain ⟨_,closed,_,stored⟩ := ElementLoan.restored ran
  have loan : readByteView s i = .ok v := by simp [readByteView,live lent.descriptor,bind,Except.bind,pure,Except.pure]
  obtain ⟨_,retired⟩ := returned_exact initial.packed read loan (same ▸ live lent.source) closed
  refine ⟨_,_,_,_,lent,read,eq.trans lent.length.symm,retired,?_⟩
  cases edit
  · exact stored
  · obtain ⟨w,item,at_,decoded,published⟩ := stored
    cases Except.ok.inj ((ElementLoan.held closed).symm.trans (same ▸ live lent.source))
    cases Except.ok.inj (at_.symm.trans loan)
    obtain ⟨_,stored⟩ := lent.stored
    have ext : v.external := by rw [ByteView.external,stored]; rfl
    rw [if_pos ext,show m.regions[v.region]! = data from Store.held_payload read] at decoded
    exact ⟨_,decoded,by rwa [same]⟩

private theorem retire (held : Holds q s before) (initial : Inventory base m (locals q s before))
    (unique : before.Nodup) (same : Same q after s out.slots)
    (on : i ∈ before) (rest : after = before.filter (· != i))
    (lent : Lent q s i v parent orig) (gone : Reclaimed m out.mem v.region) : Progress base q s after out := by
  have kept : Holds q s after := held.restrict (by rw [rest]; exact fun _ h => (List.mem_filter.mp h).1)
  refine ⟨same.input,kept.transfer same,?_⟩
  rw [apart unique on,lent.descriptor,←rest] at initial
  rw [same.locals]
  obtain ⟨_,stored⟩ := lent.stored
  simp only [claim,stored,ByteRegion.stored?,Option.elim_some] at initial
  exact initial.release (stored ▸ gone)

theorem primitive (width : s.size = q.decl.slots.length) (held : Holds q s before)
    (initial : Inventory base m (locals q s before)) (prior : before.Nodup) (next : after.Nodup)
    (law : transfer p q before after op y n) (ran : runOp policy s m op = .ok out) :
    Progress base q s after out := by
  by_cases ordinary : staticStep op
  · obtain ⟨rfl,stable⟩ := steady ordinary law
    have rel := preserve stable ran
    refine ⟨rel.input,held.transfer rel,?_⟩
    rw [rel.locals]
    apply initial.preserve (Backing.extents ran ?_ ?_)
    · unfold Operation.lend?; split <;> first | contradiction | rfl
    · unfold Operation.restore?; split <;> first | contradiction | rfl
  unfold staticStep at ordinary
  split at ordinary
  · obtain ⟨check,other⟩ := Bool.and_eq_true_iff.mp law
    obtain ⟨kind,start⟩ := of_decide_eq_true check
    obtain ⟨parent,data,at_,payload,eq⟩ := issue ran
    exact lend width held initial next start (preserve other ran) at_
      (by simpa [Snapshot,kind] using payload) _ rfl rfl (by simp [physical,kind]) eq
  · obtain ⟨check,other⟩ := Bool.and_eq_true_iff.mp law
    obtain ⟨kind,src,_,on,rest⟩ := of_decide_eq_true check
    obtain ⟨_,_,_,_,_,lent,_,_,_,_,_,gone⟩ := recovered kind src held prior on initial ran
    exact retire held initial prior (preserve other ran) on rest lent gone
  · obtain ⟨check,other⟩ := Bool.and_eq_true_iff.mp law
    obtain ⟨kind,start⟩ := of_decide_eq_true check
    obtain ⟨parent,len,items,at_,payload,eq⟩ := ElementLoan.lent ran
    refine lend width held initial next start (preserve other ran) (FrameOccupancy.Composition.source_slot at_)
      (by rw [Snapshot,kind]; exact ⟨len,items,payload,rfl⟩) _ rfl rfl ?_ eq
    rw [Backing.object_extent]
    simp [physical,kind,ObjectShape.layout,ByteArray.size]
  · obtain ⟨check,other⟩ := Bool.and_eq_true_iff.mp law
    obtain ⟨_,src,_,on,rest⟩ := of_decide_eq_true check
    obtain ⟨_,_,_,_,lent,_,_,gone,_⟩ := recoveredElements src held prior on initial ran
    exact retire held initial prior (preserve other ran) on rest lent gone
  · contradiction

end Vive.Core.Reference.OctetLifetime
