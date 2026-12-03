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
  storage : Inventory base out.mem (locals out.slots after)

private theorem lend (width : s.size = q.decl.slots.length) (held : Holds q s before) (initial : Inventory base m (locals s before))
    (unique : after.Nodup) (law : transfer p q before after (.lendOctets i root) y n)
    (ran : runOp policy s m (.lendOctets i root) = .ok out) : Progress base q s after out := by
  obtain ⟨start,other⟩ := Bool.and_eq_true_iff.mp law
  obtain ⟨bound,distinct,src,added,keep⟩ := of_decide_eq_true start
  have same := preserve other ran
  obtain ⟨parent,data,at_,payload,rfl⟩ := issue ran
  let v : ByteView := ⟨m.regions.size,0,data.size⟩
  let t := s.set! i (some (.byteView v))
  have selected : t[i]! = some (.byteView v) := by
    simp [t,Array.set!_eq_setIfInBounds,show i < s.size by omega,CallInventory.value_eq_join]
  have fresh : Lent q t i v parent data :=
    ⟨selected,by rw [src,show t[root]! = s[root]! from Ownership.set_other _ _ distinct];exact at_,payload,rfl,rfl⟩
  change Same q before s t at same
  refine ⟨same.input,?_,?_⟩
  · apply Holds.put _ fresh
    rw [←keep]
    exact held.transfer same
  · change Inventory base {m with regions := m.regions.push data} (locals t after)
    rw [apart unique added,selected,←keep,same.locals]
    exact initial.push data

/-- The raw return selects an outstanding materialization of its
    actual source. Its final bytes have the same initialized extent. -/
def Recovered (q : CheckedProc) (s : Slots) (m : Memory) (i : Nat) (edit : Bool) (out : Effect) :=
  ∃ v parent original bytes value, Lent q s i v parent original ∧ (store m).read v.region = some bytes ∧
    bytes.size = original.size ∧ Restoration bytes edit parent value ∧
    out.slots = s.set! (source q i) (some value) ∧ Reclaimed m out.mem v.region

private theorem live (here : s[i]! = some v) : liveAt s i = .ok v := by
  simp only [liveAt,←CallInventory.value_eq_join,here]

theorem recovered (same : source q i = root) (held : Holds q s before) (unique : before.Nodup)
    (on : i ∈ before) (initial : Inventory base m (locals s before))
    (ran : runOp policy s m (.returnOctets i root edit) = .ok out) : Recovered q s m i edit out := by
  obtain ⟨v,parent,original,lent⟩ := held i on
  obtain ⟨data,read,eq⟩ := lent.backed initial unique on
  obtain ⟨⟨value,n⟩,returned,done⟩ := Result.bind_ok ran
  cases done
  have loan : readByteView s i = .ok v := by simp [readByteView,live lent.descriptor,bind,Except.bind,pure,Except.pure]
  obtain ⟨storage,retired⟩ := returned_exact initial.packed read loan (same ▸ live lent.source) returned
  exact ⟨v,parent,original,data,value,lent,read,eq.trans lent.length.symm,storage,by rw [same],retired⟩

private theorem retire (held : Holds q s before) (initial : Inventory base m (locals s before))
    (unique : before.Nodup) (law : transfer p q before after (.returnOctets i root edit) y n)
    (ran : runOp policy s m (.returnOctets i root edit) = .ok out) : Progress base q s after out := by
  obtain ⟨end_,other⟩ := Bool.and_eq_true_iff.mp law
  obtain ⟨src,_,on,rest⟩ := of_decide_eq_true end_
  have same := preserve other ran
  have kept : Holds q s after := held.restrict (by rw [rest]; exact fun _ h => (List.mem_filter.mp h).1)
  obtain ⟨v,parent,orig,data,value,lent,_,_,_,_,gone⟩ := recovered src held unique on initial ran
  refine ⟨same.input,kept.transfer same,?_⟩
  rw [apart unique on,lent.descriptor,←rest] at initial
  rw [same.locals]
  exact initial.release gone

theorem primitive (width : s.size = q.decl.slots.length) (held : Holds q s before)
    (initial : Inventory base m (locals s before)) (prior : before.Nodup) (next : after.Nodup)
    (law : transfer p q before after op y n) (ran : runOp policy s m op = .ok out) :
    Progress base q s after out := by
  by_cases ordinary : staticStep op
  · obtain ⟨rfl,stable⟩ := steady ordinary law
    have rel := preserve stable ran
    refine ⟨rel.input,held.transfer rel,?_⟩
    rw [rel.locals]
    exact initial.preserve (Backing.extents ran (by rintro _ _ rfl; contradiction) (by rintro _ _ _ rfl; contradiction))
  unfold staticStep at ordinary
  split at ordinary
  · exact lend width held initial next law ran
  · exact retire held initial prior law ran
  · contradiction

end Vive.Core.Reference.OctetLifetime
