-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import ViveProofs.Renderer.ByteAccess.Emission
import ViveProofs.Renderer.ByteAccess.Effects

/-! Project the actual generic instruction emitter to the source
    and effects of its checked byte-access blocks. -/
namespace ViveProofs.Renderer.ByteAccess
open Vive.Core

open Native (Emitter GuardedAccess)
open Native.ByteAccess (Index)
open Renderer.Statement (plain)
open Reference

def index (e : Emitter) (pc : Nat) (op : Op) (arg : Arg) (body : Optimizer.Body)
    (gate : Option (GuardedAccess e.proc e.elisions.descriptors)) : Index :=
  let resolved := Native.GuardedAccess.resolve e.toProcedure pc op body gate
  ⟨arg,resolved.2.getD (e.arg arg),resolved.1⟩

theorem expression (e : Emitter) (body : Optimizer.Body) (op : Op) (idx : Arg) (pc : Nat) :
    (index e pc op idx body none).expression = e.arg idx := by
  unfold index Native.GuardedAccess.resolve
  cases Optimizer.Elision.sameAddress e.proc pc op <;> rfl

def owner (e : Emitter) (src : Nat) (l : ByteLayout) :=
  if l == .u8 then e.contents src else .ok (e.place src)

variable {e : Emitter} {gate : Option (GuardedAccess e.proc e.elisions.descriptors)}

theorem read_emission :
    let op : Op := .byteLoad dst src idx l
    Native.Instructions.emitOp e plans pc op yes no body gate fits win =
      (owner e src l).map (fun view =>
        Native.ByteAccess.read (e.place dst) view (index e pc op idx body gate)
          (e.toProcedure.readField pc l) false yes no) := by
  dsimp only [Native.Instructions.emitOp,index,owner]
  simp only [Bool.not_false,Bool.true_and]
  cases Native.GuardedAccess.resolve _ _ _ _ _
  cases (l == .u8) <;> cases e.contents src <;> rfl

theorem write_emission :
    let op : Op := .byteStore dst idx val l
    Native.Instructions.emitOp e plans pc op yes no body gate fits win =
      .ok (Native.ByteAccess.write (e.place dst) (index e pc op idx body gate)
        l (e.arg val) (e.storedWords.admits pc val l) yes no) := by
  dsimp only [Native.Instructions.emitOp,index]
  cases Native.GuardedAccess.resolve _ _ _ _ _
  rfl

theorem read_instruction
    (made : Native.Instructions.emitOp e plans pc (.byteLoad dst src idx l) yes no body gate fits win = .ok stmt) :
    let i := index e pc (.byteLoad dst src idx l) idx body gate
    ∃ view, owner e src l = .ok view ∧ Source {view, pos := i.expression, dst := e.place dst}
      .load false yes no (plain uses stmt) (readPlan i (e.toProcedure.readField pc l) false) := by
  rw [read_emission] at made
  cases found : owner e src l <;> rw [found] at made
  · contradiction
  · cases Except.ok.inj made
    exact ⟨_,rfl,read_source ..⟩

theorem write_instruction
    (made : Native.Instructions.emitOp e plans pc (.byteStore dst idx val l) yes no body gate fits win = .ok stmt) :
    let i := index e pc (.byteStore dst idx val l) idx body gate
    Source {view := e.place dst, pos := i.expression, value := e.arg val}
      .store false yes no (plain uses stmt) (writePlan i l (e.storedWords.admits pc val l)) := by
  rw [write_emission] at made
  cases Except.ok.inj made
  exact write_source ..

/-- One concrete derivation of the complete C statement, with equal
    reference effects on every modeled host order and swap profile. -/
def Reads (e : Emitter) (dst src : Nat) (i : Index) (l : ByteLayout) (yes no : Nat) (text : String)
    (policy : RunPolicy) (s : Slots) (m : Memory) (view : ByteView) (input : Inputs) :=
  ∃ name block, owner e src l = .ok name ∧
    Source {view := name, pos := i.expression, dst := e.place dst} .load false yes no text block ∧
    ∀ host, block.Safe host input view m ∧
      runOp policy s m (.byteLoad dst src i.original l) = .ok (loaded dst s m (block.load host input view m))

def Writes (e : Emitter) (dst : Nat) (i : Index) (val : Arg) (l : ByteLayout) (yes no : Nat) (text : String)
    (policy : RunPolicy) (s : Slots) (m : Memory) (view : ByteView) (input : Inputs) :=
  ∃ (external : view.external) (block : Block), Source {view := e.place dst, pos := i.expression, value := e.arg val}
    .store false yes no text block ∧ ∀ host, block.Safe host input view m ∧
      runOp policy s m (.byteStore dst i.original val l) = .ok (stored s m (block.store host input view m external))

theorem load
    (made : Native.Instructions.emitOp e plans pc (.byteLoad dst src idx l) yes no body gate fits win = .ok stmt)
    (full : e.toProcedure.readField pc l = .full l) (len : input.length.toNat = view.length)
    (base : readByteView s src = .ok view) (backed : CopyBytes.Backed m view)
    (position : readArg s idx = .ok input.pos)
    (ok : BoundsOK input (Native.GuardedAccess.resolve e.toProcedure pc (.byteLoad dst src idx l) body gate).1 l) :
    Reads e dst src (index e pc (.byteLoad dst src idx l) idx body gate) l yes no (plain uses stmt) policy s m view input := by
  obtain ⟨name,own,src_⟩ := read_instruction (uses := uses) made
  rw [full] at src_
  exact ⟨name,_,own,src_,fun _ => ⟨read_safe len backed (Nat.zero_lt_succ 63) (addresses_of_read position) ok,
    run_load len base position ok⟩⟩

theorem store
    (made : Native.Instructions.emitOp e plans pc (.byteStore dst idx val l) yes no body gate fits win = .ok stmt)
    (len : input.length.toNat = view.length) (base : readByteView s dst = .ok view) (backed : CopyBytes.Backed m view)
    (position : readArg s idx = .ok input.pos) (word : readArg s val = .ok input.value)
    (ok : BoundsOK input (Native.GuardedAccess.resolve e.toProcedure pc (.byteStore dst idx val l) body gate).1 l)
    (small : FitsOK input (e.storedWords.admits pc val l) l) (external : view.external) :
    Writes e dst (index e pc (.byteStore dst idx val l) idx body gate) val l yes no (plain uses stmt) policy s m view input := by
  exact ⟨external,_,write_instruction made,fun _ => ⟨write_safe len backed (addresses_of_read position) ok small,
    run_store len base position word ok small external⟩⟩

end ViveProofs.Renderer.ByteAccess
