-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Liveness.Joins

/-! Relate the edge-local release decision to the least set of required
    values. A released slot is eligible for an implicit lifetime end,
    available after the operation and outside the demands at its target. -/
namespace ViveProofs.Cost.Liveness.Release

open Vive.Core Check.LoanLiveness

def eligible (d : Proc) (slots : Array Slot) (i : Nat) :=
  i ≥ d.args.length && slots[i]!.ty.isLoan && slots[i]!.byteSource.isNone

theorem locals_eq (d : Proc) (slots : Array Slot) :
    localLoans d slots = (List.range slots.size).filter (eligible d slots) := by
  have ordered : slots.toList.zipIdx = (List.range slots.size).map (fun i => (slots[i]!,i)) := by
    apply List.ext_getElem
    · simp
    intro i hi _
    have bound : i < slots.size := by simpa using hi
    simp [getElem!_pos slots i bound]
  rw [localLoans,Vive.Analysis.Indexed.filterMapArray,ordered,List.filterMap_map,←List.filterMap_eq_filter]
  rfl

def ends (p : Plan) (pc dst : Nat) (e : Edge) :=
  p.mask &&& without (Joins.after e p.live[pc]!) p.live[dst]!

def releases (p : Plan) (pc dst : Nat) (e : Edge) := p.locals.filter (ends p pc dst e).testBit

structure Guarded (a : Input) (p : Plan) : Prop where
  ready : Ready a.problem a.width
  locals : p.locals = localLoans a.decl a.slots
  mask : p.mask = a.seed
  info : p.info = a.problem.info
  schedule : (p.live,p.first) = holdUntilJoin a.code a.problem.info a.problem.live
  grows : Joins.More a.problem.live p.live
  pair : ∀ q ∈ Joins.pairs a.code, Joins.Handoff p.info q a.problem.live p.live
  first : ∀ i, p.first.contains i ↔ ∃ q ∈ Joins.pairs a.code, q.left = i

variable {a : Input} {p : Plan}

theorem guarded (h : ControlFlow.Graph code) : Guarded (input callees quiet d code) (plan callees quiet d code) := by
  let a := input callees quiet d code
  have ok : Ready a.problem a.width := valid (fun pc hi => (h.get pc hi).successors)
  have size : a.problem.live.size = code.size := (least ok).valid.1
  obtain ⟨more,paired⟩ := Joins.extended_all h a.problem.info _ size
  have locals : Vive.BitMask.indices a.slots.size a.seed = localLoans a.decl a.slots := by
    rw [Input.seed,locals_eq,maskOf,Vive.BitMask.indices_filter]
  exact ⟨ok,locals,rfl,rfl,rfl,more,paired,fun _ => Joins.first_iff⟩

theorem Guarded.mask_eq (ok : Guarded a p) : p.mask = maskOf p.locals := by rw [ok.mask,ok.locals]; rfl

theorem Guarded.covers (ok : Guarded a p) (here : pc < a.code.size) (h : Needed a.problem pc i) :
    p.live[pc]!.testBit i := by
  have in_ : pc < a.problem.live.size := (least ok.ready).valid.1.symm ▸ here
  exact ok.grows.included pc in_ i ((live_iff ok.ready here).mpr h)

theorem Guarded.release_iff (ok : Guarded a p) :
    i ∈ releases p pc dst e ↔ i < a.width ∧ eligible a.decl a.slots i ∧
      (Joins.after e p.live[pc]!).testBit i ∧ ¬p.live[dst]!.testBit i := by
  simp [releases,ends,ok.mask_eq,mask_iff,ok.locals,locals_eq,without_iff,Input.width,and_assoc]
  exact fun _ h _ _ => h

theorem Guarded.encode (ok : Guarded a p) : maskOf (releases p pc dst e) = ends p pc dst e := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [releases,ends,ok.mask_eq,mask_iff]

structure Safe (a : Input) (dst : Nat) (slots : List Nat) : Prop where
  distinct : slots.Nodup
  eligible : ∀ i ∈ slots, i < a.width ∧ Release.eligible a.decl a.slots i
  discharged : ∀ i ∈ slots, ¬Needed a.problem dst i

theorem Guarded.safe (ok : Guarded a p) (here : dst < a.code.size) : Safe a dst (releases p pc dst e) := by
  refine ⟨?_,?_,?_⟩
  · rw [releases,ok.locals,locals_eq]
    exact List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range)
  · intro i hi
    have := ok.release_iff.mp hi
    exact ⟨this.1,this.2.1⟩
  · intro i hi need
    exact (ok.release_iff.mp hi).2.2.2 (ok.covers here need)

theorem Guarded.nonempty (ok : Guarded a p) (mask : ends p pc dst e ≠ 0) : releases p pc dst e ≠ [] := by
  intro empty
  rw [←ok.encode,empty] at mask
  exact mask rfl

/-- Without paired dispatches the extended masks coincide with the
    least demand sets. This yields the complete semantic criterion. -/
theorem Guarded.unpaired (h : Guarded a p) (none_ : Joins.pairs a.code = [])
    (here : pc < a.code.size) (target : dst < a.code.size) :
    i ∈ releases p pc dst e ↔ i < a.width ∧ eligible a.decl a.slots i ∧
      ((Needed a.problem pc i ∧ ¬e.written.testBit i) ∨ e.live.testBit i) ∧ ¬Needed a.problem dst i := by
  have eq : p.live = a.problem.live := by
    have schedule := h.schedule
    rw [Joins.schedule] at schedule
    simpa [Joins.chain,none_] using congrArg Prod.fst schedule
  rw [h.release_iff,eq,Joins.after_iff,live_iff h.ready here,live_iff h.ready target]

end ViveProofs.Cost.Liveness.Release
