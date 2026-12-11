-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Compiler.ByteLiterals.Intern
import Vive.Core.Reference.Operations
import Vive.Core.Reference.ByteRegion
import Vive.Core.ByteMoveMemory
import Vive.Compiler.Package.Reference

/-! Reference byte loads at procedure entry observe the original bytes
    in the compiler slot, including zero and bytes outside UTF-8. -/
namespace ViveProofs.Compiler.ByteLiterals
open Vive.Core

open Vive.Core.Reference

/-- The initial literal descriptors borrow the complete payload. -/
def view (b : ByteLiteral) : ByteView := ⟨b.region,0,b.data.size⟩

theorem literal_source (h : s.byteLiteral = some b) : (s : Slot).byteSource = some (.literal b) := by
  unfold Slot.byteLiteral at h
  split at h
  · cases Option.some.inj h; assumption
  · contradiction

theorem entry (q : CheckedProc) (args : Slots)
    (localSlot : q.decl.locals[i]? = some s) (h : s.byteLiteral = some b) :
    (entrySlots q args)[args.size+i]? = some (some (.byteView (view b))) := by
  rw [entrySlots, Array.getElem?_append_right (by omega), Array.getElem?_map,
    show args.size + i - args.size = i by omega, List.getElem?_toArray, localSlot]
  change some ((s.byteSource.bind (initialView args)).map Value.byteView) = _
  rw [literal_source h]
  rfl

/-- Regular host entry initializes the pool before appending regions
    for externally supplied handles. -/
def Loaded (p : Checked) (m : Memory) : Prop :=
  ∃ extra, m.regions = p.byteData.map ByteArray.mk ++ extra

theorem Loaded.initial : Loaded p {regions := p.byteData.map ByteArray.mk} := ⟨#[], Array.append_empty.symm⟩

theorem Linked.region (h : Linked p) (live : Contains p b) (mem : Loaded p m) :
    m.regions[b.region]? = some ⟨b.data⟩ := by
  obtain ⟨_, eq⟩ := mem
  have value := h.lookup live
  obtain ⟨valid, same⟩ := Array.getElem?_eq_some_iff.mp value
  simp [eq, Array.getElem?_append, valid, same]

/-- Read a selected octet into the destination or refuse the load at
    the first position outside the payload, preserving memory. -/
def loadResult (payload : Payload) (i dst : Nat) (slots : Slots) (m : Memory) : Effect :=
  match payload[i]? with
  | some c => ⟨true, slots.set! dst (some (.word c.toUInt64)), m⟩
  | none => ⟨false, slots, m⟩

theorem Linked.load_arg (h : Linked p) (mem : Loaded p m) (member : q ∈ p.procs)
    (at_ : q.decl.locals[j]? = some slot) (literal : slot.byteLiteral = some b)
    (args : Slots) (index : readArg (entrySlots q args) arg = .ok i) :
    runOp policy (entrySlots q args) m (.byteLoad dst (args.size+j) arg .u8) =
      .ok (loadResult b.data i.toNat dst (entrySlots q args) m) := by
  have value := h.region ⟨q,member,slot,List.mem_of_getElem? at_,literal⟩ mem
  have localView : readByteView (entrySlots q args) (args.size+j) = .ok (view b) := by
    rw [readByteView, liveAt, entry q args at_ literal]
    rfl
  unfold loadResult
  cases found : b.data[i.toNat]? with
  | some c =>
    obtain ⟨region, eq⟩ := Array.getElem?_eq_some_iff.mp value
    obtain ⟨fits, byte⟩ := Array.getElem?_eq_some_iff.mp found
    have valid : (ByteArray.mk b.data)[i.toNat]! = c := by
      rw [getElem!_pos (ByteArray.mk b.data) _ fits]
      exact byte
    rw [ByteMoveMemory.load_octet _ localView index fits]
    simp only [view, Nat.zero_add, ByteRegion.get_stored, getElem!_pos m.regions b.region region, eq, valid]
  | none =>
    have bad := Array.getElem?_eq_none_iff.mp found
    have past : (view b).length < i.toNat + ByteLayout.u8.bytes := by
      change b.data.size < i.toNat + 1
      omega
    simp [runOp, localView, past, index, bind, Except.bind, pure, Except.pure]

theorem Linked.load (h : Linked p) (mem : Loaded p m) (member : q ∈ p.procs)
    (at_ : q.decl.locals[j]? = some slot) (literal : slot.byteLiteral = some b)
    (args : Slots) (i : UInt64) :
    runOp policy (entrySlots q args) m (.byteLoad dst (args.size+j) (.lit i) .u8) =
      .ok (loadResult b.data i.toNat dst (entrySlots q args) m) :=
  h.load_arg mem member at_ literal args rfl

/-- Contents are unchanged between the original slot and the initial
    reference memory of the reindexed procedure. -/
theorem intern_load (p : Checked) (member : q ∈ p.procs) (at_ : q.decl.locals[j]? = some slot)
    (literal : slot.byteLiteral = some b) (mem : Loaded (ByteLiterals.intern p) m) (args : Slots) (i : UInt64) :
    let proc := relocate (finalPool p) q
    let slots := entrySlots proc args
    proc ∈ (ByteLiterals.intern p).procs ∧
      runOp policy slots m (.byteLoad dst (args.size+j) (.lit i) .u8) = .ok (loadResult b.data i.toNat dst slots m) := by
  let pool := finalPool p
  have included : relocate pool q ∈ (ByteLiterals.intern p).procs := by
    rw [intern_eq]
    exact List.mem_map.mpr ⟨q,member,rfl⟩
  have seen : (relocate pool q).decl.locals[j]? = some (reindex pool slot) := by
    simp [relocate, at_]
  have content : (reindex pool slot).byteLiteral = some {b with region := pool.idxOf b.data} := by
    simp [literal]
  exact ⟨included, (linked p).load mem included seen content args i⟩

open Vive.Compiler.Package (BytePayloads bindByteData byteInitializer evaluateBytes)

/-- A linked slot receives the bytes selected by its name and extent.
    Only the byte source changes. -/
theorem linked_slot_iff {s : Slot} (bytes : BytePayloads) (linked : s.byteLiteral.bind (·.linked) = some (name,size)) :
    bindByteData.bindSlot bytes s = .ok t ↔
      ∃ data, bytes[name]? = some data ∧ data.size = size ∧ t = {s with byteSource := some (.literal {data})} := by
  simp only [bindByteData.bindSlot,linked]
  cases bytes[name]? with
  | none => simp
  | some data =>
    by_cases valid : data.size = size <;> simp [valid,bind,Except.bind,pure,Except.pure]
    exact eq_comm

/-- Successful generation observes the initializer's single zero-filled
    argument after a normal Reference return with no allocation attempts. -/
theorem evaluated (ok : evaluateBytes units root size fuel bytes = .ok data) :
    ∃ src p report, byteInitializer units root = .ok src ∧ bindByteData src bytes = .ok p ∧
      runHostObserved p root [.mutbytes ⟨Array.replicate size 0⟩] fuel = .ok (report,#[data]) ∧
      report.ok ∧ report.fault = none ∧ report.allocationsAttempted = 0 := by
  unfold evaluateBytes at ok
  obtain ⟨src,read,ok⟩ := Result.bind_ok ok
  obtain ⟨p,bound,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨report,regions⟩,ran,ok⟩ := Result.bind_ok ok
  dsimp only at ok
  cases fault : report.fault <;> rw [fault] at ok <;> dsimp only at ok
  case some => contradiction
  split at ok <;> try contradiction
  rename_i success
  split at ok <;> try contradiction
  rename_i noAlloc
  rcases regions with ⟨_ | ⟨actual,_ | rest⟩⟩
  · contradiction
  · have same : actual = data := Except.ok.inj ok
    cases same
    exact ⟨src,p,report,read,bound,ran,success,fault,eq_of_beq noAlloc⟩
  · contradiction

end ViveProofs.Compiler.ByteLiterals
