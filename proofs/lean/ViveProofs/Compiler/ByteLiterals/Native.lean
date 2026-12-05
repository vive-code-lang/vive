-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Compiler.ByteLiterals.Native.Worker
import ViveProofs.Compiler.ByteLiterals.Binding

/-! An inline literal has the same payload in the generated
    vv_bytes initializer and in the initial reference region. -/
namespace ViveProofs.Compiler.ByteLiterals.Native
open Vive.Core

open Vive.Core.Native (Emitter WorkerPlan variantFrame)
open Diagnostics.Debug.Definition (adjusted)
open Reference

/-- The C string storage model includes a trailing zero. Its descriptor bounds the view
    to the payload, including any zeroes explicitly present in it. -/
theorem storage (e : Emitter) (i : Nat) (b : ByteLiteral)
    (code : Declaration (e.place i) ((e.byteLiteralDecl i b).toList ++ after) bytes rest) :
    let object := bytes ++ [0]
    (object.take b.data.size).toArray = b.data ∧ object[b.data.size]? = some 0 := by
  obtain ⟨_,rfl,_⟩ := (emitted_iff ..).mp code
  simp

theorem region_independent (e : Emitter) (i : Nat) (a b : ByteLiteral)
    (same : a.data = b.data) (link : a.linked = b.linked) :
    e.byteLiteralDecl i a = e.byteLiteralDecl i b := by
  unfold Emitter.byteLiteralDecl
  rw [same,link]

/-- A worker-local declaration and the corresponding initial reference
    view carry the same octets. The reference load receives precisely
    the byte indicated by the C payload, or refuses outside it. -/
theorem at_entry (e : Emitter) (link : Linked p) (loaded : Loaded p m) (member : e.proc ∈ p.procs)
    (here : e.proc.decl.locals[j]? = some slot) (value : slot.byteLiteral = some b) (plain : b.linked = none)
    (args : Slots) (arity : args.size = e.argumentCount) (at_ : UInt64) :
    let i := e.argumentCount + j
    ∃ bytes, readDeclaration (e.place i) ((e.byteLiteralDecl i b).toList ++ rest) = some (bytes,rest) ∧
      (m.regions[b.region]?).map (fun region => region.data.toList) = some bytes ∧
      runOp policy (entrySlots e.proc args) m (.byteLoad dst i (.lit at_) .u8) =
        .ok (loadResult bytes.toArray at_.toNat dst (entrySlots e.proc args) m) := by
  refine ⟨_,read_emitted e _ b plain,?_,?_⟩
  · rw [link.region ⟨_,member,slot,List.mem_of_getElem? here,value⟩ loaded]
    rfl
  · rw [←arity]
    exact link.load loaded member here value args at_

/-- Given the bound slots retained by elaboration and a worker for the
    relocated procedure, reparsing the actual C declaration yields the
    bytes of the original source spelling. -/
theorem from_source (e : Emitter)
    (bound : (ByteLiterals.decode text).map (fun data => ByteLiterals.bind before data loc) = .ok (name, after))
    (retained : ∀ s ∈ after, s ∈ q.decl.locals) (worker : e.proc = relocate pool q) :
    ∃ (j : Nat) (slot : Slot) (b : ByteLiteral), e.proc.decl.locals[j]? = some slot ∧
      slot.name = name ∧ slot.byteLiteral = some b ∧ Grammar.ByteLiterals.Literal text b.data.toList ∧
      readDeclaration (e.place (e.argumentCount+j)) (e.byteLiteralDecl (e.argumentCount+j) b).toList =
        some (b.data.toList,[]) := by
  obtain ⟨j,s,b,site,named,literal,plain,source⟩ := bound_slot bound retained
  let next := {b with region := pool.idxOf b.data}
  refine ⟨j,reindex pool s,next,?_,?_,?_,source,?_⟩
  · simp [worker,relocate,site]
  · simpa [reindex,literal] using named
  · simp [next,literal]
  · simpa using read_emitted (rest := []) e (e.argumentCount+j) next plain

/-- If elaboration retains the reindexed local descriptors, the source
    spelling determines the payload at an actual initializer in every
    selected C variant. -/
theorem Initializers.spelling {w : WorkerPlan} (init : Initializers orig w unit)
    (bound : (ByteLiterals.decode text).map (fun data => ByteLiterals.bind before data loc) = .ok (name, after))
    (retained : ∀ s ∈ after, reindex pool s ∈ orig.decl.locals) :
    ∃ (j : Nat) (slot : Slot) (b : ByteLiteral), orig.decl.locals[j]? = some slot ∧
      slot.name = name ∧ slot.byteLiteral = some b ∧ Grammar.ByteLiterals.Literal text b.data.toList ∧
      ∀ frame ∈ w.bodies, ∃ pos tail,
        let emitter := variantFrame frame.variant (adjusted w).toEmitter
        readDeclaration (emitter.place (orig.decl.args.length+j)) (unit.toList.drop pos) =
          some (b.data.toList,tail) := by
  obtain ⟨data,source,bind⟩ := source_binding.mp bound
  obtain ⟨slot,localSlot,named,b,lit,plain,rfl⟩ := bind.contains
  obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp (retained slot localSlot)
  let copy := {b with region := pool.idxOf b.data}
  have literal : (reindex pool slot).byteLiteral = some copy := by simp [copy,lit]
  exact ⟨j,_,copy,found,by simpa [reindex,lit] using named,literal,source,
    fun frame chosen => (init frame chosen found literal).read plain⟩

end ViveProofs.Compiler.ByteLiterals.Native
