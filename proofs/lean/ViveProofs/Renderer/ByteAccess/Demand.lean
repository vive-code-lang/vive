-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Demand.Payload
import ViveProofs.Renderer.ByteAccess.Instruction
import ViveProofs.Renderer.ByteAccess.Evidence

/-! Narrowing a byte load preserves its refusal boundary and the
    demanded bits. The mask is the input to physical window selection. -/
namespace ViveProofs.Renderer.ByteAccess.Demand
open Vive.Core

open Native (Emitter GuardedAccess)
open Native.ByteAccess (Index)
open Renderer.Statement (plain)
open Reference

/-- The requested site emits a full field or uses the result of
    the producer for this logical width and demand mask. -/
def Chosen (l : ByteLayout) (mask : UInt64) (f : BitDemand.Footprint) :=
  f = .full l ∨ BitDemand.window? l mask = some f

theorem Chosen.window (chosen : Chosen l mask f) : ∃ low, Window l mask f low := by
  rcases chosen with rfl|h
  · exact ⟨0,full ..⟩
  · exact (selected h).2

theorem choice {plan : BitDemand.Plan} (issued : plan.windows[pc]? = BitDemand.window? l mask) :
    Chosen l mask (plan.read pc l) := by
  unfold BitDemand.Plan.read
  rw [issued]
  cases got : BitDemand.window? l mask with
  | none => exact .inl rfl
  | some f =>
    obtain ⟨_,_,valid⟩ := selected got
    simpa only [valid.logical,ite_true] using (show Chosen l mask f from .inr got)

theorem Window.shifted (w : Window l mask f low) : f.shift < 64 := by
  rw [w.shift]
  have := w.width
  omega

def observe (mask : UInt64) : Option UInt64 → Option UInt64 := Option.map (· &&& mask)

/-- The admitted native path performs a defined shift and reads
    within the logical bounds. Its observation retains refusal and
    every requested bit of successful output. -/
theorem Window.transfer {i : Index} (selected : Window l mask f low)
    (len : input.length.toNat = v.length) (backed : CopyBytes.Backed m v)
    (same : addresses i.original input.pos) (ok : BoundsOK input i.bounds l) :
    (readPlan i f octets).Safe host input v m ∧
      observe mask ((readPlan i f octets).load host input v m) =
        observe mask ((readPlan i (.full l) octets).load host input v m) := by
  have use_ : BoundsOK input i.bounds f.logical := selected.logical ▸ ok
  have one : f.logical = .u8 → f = .full .u8 := fun h => selected.single (selected.logical.symm.trans h)
  refine ⟨read_safe len backed selected.shifted same use_,?_⟩
  rw [load_plan one same use_,load_plan (fun h => congrArg BitDemand.Footprint.full h) same ok,full_payload,selected.logical]
  simp only [BitDemand.Footprint.full]
  split <;> simp [observe, selected.equal]

def ReadsDemand (mask : UInt64) (e : Emitter) (dst src : Nat) (i : Index) (l : ByteLayout) (yes no : Nat)
    (text : String) (policy : RunPolicy) (s : Slots) (m : Memory) (view : ByteView) (input : Inputs) :=
  ∃ name block, owner e src l = .ok name ∧
    Source {view := name, pos := i.expression, dst := e.place dst} .load false yes no text block ∧
    ∃ value, runOp policy s m (.byteLoad dst src i.original l) = .ok (loaded dst s m value) ∧
      ∀ host, block.Safe host input view m ∧ observe mask (block.load host input view m) = observe mask value

private theorem fixed (i : Index) (ok : BoundsOK input i.bounds l) (same : addresses i.original input.pos)
    (v : ByteView) (m : Memory) (h₁ h₂ : ByteIO.Host) :
    (readPlan i (.full l) false).load h₁ input v m = (readPlan i (.full l) false).load h₂ input v m := by
  rw [load_plan (fun h => congrArg BitDemand.Footprint.full h) same ok,load_plan (fun h => congrArg BitDemand.Footprint.full h) same ok]

variable {e : Emitter} {gate : Option (GuardedAccess e.proc e.elisions.descriptors)}

theorem load
    (made : Native.Instructions.emitOp e plans pc (.byteLoad dst src idx l) yes no body gate fp win = .ok stmt)
    (chosen : Chosen l mask (e.bitDemand.read pc l)) (len : input.length.toNat = view.length)
    (base : readByteView s src = .ok view) (backed : CopyBytes.Backed m view)
    (position : readArg s idx = .ok input.pos)
    (ok : BoundsOK input (Native.GuardedAccess.resolve e.toProcedure pc (.byteLoad dst src idx l) body gate).1 l) :
    ReadsDemand mask e dst src (index e pc (.byteLoad dst src idx l) idx body gate) l yes no
      (plain uses stmt) policy s m view input := by
  let i := index e pc (.byteLoad dst src idx l) idx body gate
  let portable : ByteIO.Host := ⟨none,false⟩
  have same : addresses i.original input.pos := addresses_of_read position
  obtain ⟨name,desc,source⟩ := read_instruction (uses := uses) made
  have actual : Chosen l mask (e.toProcedure.readField pc l) := by
    unfold Optimizer.Procedure.readField
    split
    · exact .inl rfl
    · exact chosen
  obtain ⟨low,w⟩ := actual.window
  refine ⟨name,_,desc,source,(readPlan i (.full l) false).load portable input view m,
    run_load len base position ok,fun host => ?_⟩
  rw [fixed i ok same view m portable host]
  exact w.transfer len backed same ok

theorem justified (reach : Justified e.toProcedure pc body s)
    (made : Native.Instructions.emitOp e plans pc (.byteLoad dst src idx l) yes no body none fp win = .ok stmt)
    (chosen : Chosen l mask (e.bitDemand.read pc l)) (len : input.length.toNat = view.length)
    (base : readByteView s src = .ok view) (backed : CopyBytes.Backed m view)
    (position : readArg s idx = .ok input.pos) :
    ReadsDemand mask e dst src (index e pc (.byteLoad dst src idx l) idx body none) l yes no
      (plain uses stmt) policy s m view input :=
  load made chosen len base backed position (reach.guard rfl len base position)

end ViveProofs.Renderer.ByteAccess.Demand
