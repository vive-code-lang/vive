-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Correctness
import ViveProofs.Optimization.BitDemand.Slices
import Vive.Core.Native.Emitter

/-! Audit the footprints retained by the actual lowering. Every frame using a name must agree at each of its loads, including repeated worker variants. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open Reference Vive.Core.BitDemand.Flow
open Optimizer.Workers (Frame)

private def plans (l : Native.Lowering) := Std.HashMap.ofList (l.workerFrames.map fun w => (w.proc.decl.name,w.bitDemand))

def policy (l : Native.Lowering) : Reads := selected (plans l)

def identityOf (f : Vive.Core.BitDemand.Footprint) := (f.logical,f.layout,f.offset,f.shift)

private theorem distinct {a b : Vive.Core.BitDemand.Footprint} (eq : identityOf a = identityOf b) : a = b := by
  cases a; cases b; simp [identityOf] at eq; obtain ⟨rfl,rfl,rfl,rfl⟩ := eq; rfl

def field : Instr → Option ByteLayout
  | .step op .. => (loadSite op).map Prod.snd
  | _ => none

abbrev bound (r : Reads) (w : Frame) :=
  ∀ pair ∈ w.proc.code.toList.zipIdx, ∀ l ∈ (field pair.1).toList,
    identityOf (r w.proc.decl.name pair.2 l) = identityOf (w.bitDemand.read pair.2 l)

structure Issued (l : Native.Lowering) (root : String) where
  certificate : Certificate l.graph root (policy l)
  workers : ∀ frame ∈ l.workerFrames, bound (policy l) frame

def inspect? (l : Native.Lowering) (root : String) : Option (Issued l root) := do
  let lookup := plans l
  let picked := selected lookup
  let c ← audit l.graph root picked
  if h : ∀ frame ∈ l.workerFrames, bound picked frame then return ⟨c,h⟩
  none

variable {l : Native.Lowering} (cert : Issued l root)
include cert

theorem Issued.same (mem : w ∈ l.workerFrames) (site : w.proc.code[pc]? = some ins) (input : field ins = some layout) :
    policy l w.proc.decl.name pc layout = w.bitDemand.read pc layout :=
  distinct (cert.workers w mem (ins,pc) (indexed.mpr (by simpa using site)) layout (by simp [input]))

theorem Issued.load (mem : w ∈ l.workerFrames) (owner : w.proc ∈ l.graph.procs)
    (site : w.proc.code[pc]? = some (.step (.byteLoad dst src pos layout) y n))
    (view : readByteView s src = .ok v) (arg : readArg s pos = .ok x) :
    operation (policy l w.proc.decl.name pc) run s m (.byteLoad dst src pos layout) =
      if x.toNat + layout.bytes ≤ v.length then .ok ⟨true,s.set! dst (some (.word
        (Renderer.ByteAccess.payload v m x.toNat (w.bitDemand.read pc layout)))),m⟩ else .ok ⟨false,s,m⟩ := by
  have use := (checked cert.certificate owner site).2
  rw [BitDemand.load use view arg,cert.same mem site rfl]

theorem Issued.slice (mem : w ∈ l.workerFrames) (owner : w.proc ∈ l.graph.procs)
    (site : w.proc.code[pc]? = some (.step (.octetLoad dst src pos layout) y n))
    (view : liveAt s src = .ok (.slice cells first stop)) (arg : readArg s pos = .ok x)
    (backed : x.toNat + layout.bytes ≤ stop-first → Backed cells first v data x.toNat layout) :
    operation (policy l w.proc.decl.name pc) run s m (.octetLoad dst src pos layout) =
      if x.toNat + layout.bytes ≤ stop-first then .ok ⟨true,s.set! dst (some (.word
        (Renderer.ByteAccess.payload v data x.toNat (w.bitDemand.read pc layout)))),m⟩ else .ok ⟨false,s,m⟩ := by
  have use := (checked cert.certificate owner site).2
  rw [BitDemand.slice use view arg backed,cert.same mem site rfl]

theorem Issued.public (entry : l.graph.procs.find? (·.decl.name == root) = some q) :
    (Machine.exec l.graph run fuel (Machine.frame q args) [] m).map (publication q) =
      (exec (policy l) l.graph run fuel (Machine.frame q args) [] m).map (publication q) :=
  public_eq cert.certificate entry run args m fuel

end ViveProofs.Optimization.BitDemand
