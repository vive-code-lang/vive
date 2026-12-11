-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Visible
import Vive.Core.Check.ProcedureNames
import Vive.Core.SSA.Identity
import Vive.Core.Typing.Rules
import ViveProofs.Typing.Allocation

/-! Masks on the graph emitted by ordinary admission are those of
    its successful resolved source expansions. The corresponding
    public slots retain the layout used before allocation. -/
namespace ViveProofs.Typing.Producer

open Vive.Core
open Vive.Core.Check (Live)
open Vive.Core.Check.Flow

structure Issued (q : CheckedProc) (c : Config) (table : Arrivals) : Prop where
  unique : (c.scope.program.procs.map Proc.name).Nodup
  built : q.graph = SSA.build q.decl c.code (SSA.signatures c.scope.program.procs)
  slots : c.slots = c.scope.decl.slots.toArray
  layout : Admission.layout q.decl = Admission.layout c.scope.decl
  visible : Admission.frameDecl (ValueInputs.bodyScope q.decl) = Admission.frameDecl c.scope.decl
  recorded : Recorded c (q.cleanup,q.occupancy,q.implicitForgets) table

theorem Issued.selected (sent : Issued q c t) : q.graph.Selects q.decl.slots.toArray c.code := by
  rw [sent.built]
  exact SSA.build_selects _ _ _ _

theorem Issued.physical (sent : Issued q c t) (pc : Nat) :
    ∃ r : ReadMap, r.Typed q.decl.slots.toArray ∧ q.code[pc]? = c.code[pc]?.map r.instruction := by
  obtain ⟨r,sel,eq⟩ := sent.selected pc
  exact ⟨r,sel.typed,eq⟩

theorem Issued.encoded (sent : Issued q c t) : SSA.Encodes q.graph c.code := by
  rw [sent.built]
  exact SSA.build_encodes _ _ _ _

theorem Issued.children (sent : Issued q c t) (h : q.decl.childWindows ≠ []) : SSA.RetainsCoordinates c.code q.code := by
  rw [CheckedProc.code,sent.built]
  exact SSA.build_children h

theorem Issued.graph (sent : Issued q c t) : Allocation.Allocates c.code q.code := by
  intro pc
  obtain ⟨r,_,eq⟩ := sent.physical pc
  exact ⟨r,eq⟩

theorem emitted_frame {o : Admission.Origin} (done : o.Produces p concrete excluded checked)
    (member : q ∈ checked.procs) (body : Vive.Core.Typing.body q) :
    ∃ d ∈ o.source.procs, ∃ b table,
      Admission.resolveBody o.source o.scope o.raw.methods d = .ok b ∧ o.Frame q (o.candidate b) ∧
      Issued q (o.config (o.candidate b)) table := by
  obtain ⟨decl,h,b,resolve,frame⟩ := done.frame member
  obtain ⟨leaf,method⟩ := Bool.and_eq_true_iff.mp body
  obtain ⟨table,report⟩ := frame.recorded leaf (by simpa using method)
  obtain ⟨scope,bind,same,_⟩ := done.bound
  have names : (o.source.procs.map Proc.name).Nodup := same ▸ Admission.bound_unique bind
  exact ⟨decl,h,b,table,resolve,frame,names,frame.constructed,rfl,frame.layout,frame.visible,report⟩

theorem emitted {o : Admission.Origin} (done : o.Produces p concrete excluded checked)
    (member : q ∈ checked.procs) (body : Vive.Core.Typing.body q) :
    ∃ d ∈ o.source.procs, ∃ b table,
      Admission.resolveBody o.source o.scope o.raw.methods d = .ok b ∧ Issued q (o.config (o.candidate b)) table := by
  obtain ⟨d,member,b,t,hit,_,made⟩ := emitted_frame done member body
  exact ⟨d,member,b,t,hit,made⟩

theorem Issued.original (sent : Issued q c t) (here : SSA.original q.graph pc) : q.code[pc]? = c.code[pc]? := by
  obtain ⟨r,map_⟩ := sent.graph pc
  cases h : c.code[pc]?
  · rw [map_,h]; rfl
  rename_i ins
  cases ins
  case step => exact sent.encoded.step here h
  all_goals rw [map_,h]; rfl

theorem check_issued (done : check p = .ok checked) (member : q ∈ checked.procs) (body : Vive.Core.Typing.body q) :
    ∃ c table, Issued q c table := by
  obtain ⟨_,origin⟩ := check_bodies done
  obtain ⟨_,_,_,_,_,sent⟩ := emitted origin member body
  exact ⟨_,_,sent⟩

theorem recheck_issued {image : KeyLower.ConcreteImage} (done : image.recheck = .ok checked)
    (member : q ∈ checked.procs) (body : Vive.Core.Typing.body q) : ∃ c table, Issued q c table := by
  obtain ⟨_,origin⟩ := image.recheck_bodies done
  obtain ⟨_,_,_,_,_,sent⟩ := emitted origin member body
  exact ⟨_,_,sent⟩

/-- Exact occupancy and unwind membership for a particular slot
    frame at a PC of the allocated graph. -/
structure Masks (q : CheckedProc) (pc : Nat) (s : Live) : Prop where
  present : q.occupancy[pc]?.isSome
  width : s.size = q.decl.slots.length
  distinct : (q.unwindAt pc).Nodup
  occupied : ∀ i, q.occupiedAt pc i = Vive.Core.Typing.occupied s[i]!
  unwind : ∀ i, i ∈ q.unwindAt pc ↔ i < s.size ∧ q.decl.slots[i]!.ty.owns ∧ bit true s[i]!

private theorem disposal_slot (d : Proc) (s : Live) (i : Nat) :
    i ∈ disposal d s ↔ i < d.slots.length ∧ d.slots[i]!.ty.owns ∧ bit true s[i]! := by
  simp only [disposal,List.mem_filter,Check.ownerOrder_mem]
  constructor
  · rintro ⟨⟨slot,h,owns⟩,present⟩
    refine ⟨(List.getElem?_eq_some_iff.mp h).1,?_,present⟩
    simpa [getElem!_def,h] using owns
  rintro ⟨inside,owns,present⟩
  exact ⟨⟨_,getElem?_pos d.slots i inside,by simpa [getElem!_pos d.slots i inside] using owns⟩,present⟩

theorem Issued.masks (made : Issued q c table) (inside : pc < q.code.size) (row : table pc = some v) :
    Masks q pc v.live := by
  have valid := made.recorded.checked pc v row
  have marks := made.recorded.marks pc (made.graph.size ▸ inside) v row
  obtain ⟨mask,slot,agrees⟩ := marks.occupied
  change q.occupancy[pc]? = _ at slot
  have order : q.unwindAt pc = disposal c.scope.decl v.live := by
    unfold CheckedProc.unwindAt CheckedProc.unwindAt?
    have list := marks.cleanup
    change q.cleanup.at? pc = _ at list
    rw [list]; rfl
  have width : v.live.size = c.scope.decl.slots.length := by simpa [made.slots] using valid.carries.shape.width
  refine ⟨by simp [slot],width.trans (Admission.layout_size made.layout).symm,by rw [order]; exact disposal_distinct _ _,?_,?_⟩
  · intro i
    simpa [CheckedProc.occupiedAt,slot,occupied] using agrees i
  intro i
  rw [order,disposal_slot,Admission.layout_ty made.layout,width]

theorem Issued.blank (made : Issued q c table) (inside : pc < q.code.size) (unreached : ¬Reaches c pc) :
    q.occupancy[pc]? = some (.narrow 0) ∧ q.unwindAt pc = [] := by
  have missing : table pc = none := by
    cases h : table pc with
    | none => rfl
    | some _ => exact (unreached ((made.recorded.active pc).mp (by simp [h]))).elim
  obtain ⟨mask,entries⟩ := made.recorded.blank pc (made.graph.size ▸ inside) missing
  change q.cleanup.at? pc = _ at entries
  exact ⟨mask,by simp [CheckedProc.unwindAt,CheckedProc.unwindAt?,entries]⟩

theorem Masks.recorded (bits : Masks q pc t.frame)
    (bounded : ∀ v ∈ t.frame.toList, Vive.Core.Typing.States.Bounded t.frame.size v) :
    Vive.Core.Typing.Recorded (Vive.Core.Typing.env p q.decl plan) q pc t := by
  refine ⟨bits.present,by simpa [Vive.Core.Typing.env] using bits.width,bits.distinct,
    fun i h => ((bits.unwind i).mp h).1,?_⟩
  rintro ⟨v,i⟩ mem
  have hit := List.mem_zipIdx_iff_getElem?.mp mem
  have found : t.frame[i]? = some v := by simpa using hit
  have valid := (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨bounded _ (List.fst_mem_of_mem_zipIdx mem),?_,?_⟩
  · simpa [getElem!_def,found] using bits.occupied i
  rw [bits.unwind]
  have slot : i < q.decl.slots.length := bits.width ▸ valid
  simp [Vive.Core.Typing.Env.ty,Vive.Core.Typing.Env.slot,Vive.Core.Typing.env,getElem!_def,resource,found,slot,valid]
  intro _
  rfl

end ViveProofs.Typing.Producer
