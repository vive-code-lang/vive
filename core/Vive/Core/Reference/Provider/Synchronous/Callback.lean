-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Synchronous.Origin
import Vive.Core.Reference.Provider.CallbackAssets

/-! The host may make ordinary callbacks, including
    refusing ones that edit the receiver, before the
    callback that faults. Its final handler invocation
    owns the current receiver and consumes it on unwind. -/
namespace Vive.Core.Reference.Provider.Synchronous

open FrameOccupancy Ownership

def Faulted (p : Checked) (policy : RunPolicy) (inner : Oracle σ) (d : Proc) (handler : CheckedProc)
    (args : Slots) (m : Memory) (h : σ) (why : String) (after : Memory) (k : σ) :=
  ∃ trace last before state tail,
    Invocations p policy inner d handler args m h trace last before state ∧
    CapturedLoans d last (callbackArgs last tail) ∧
    Composition.Inputs p.records handler.decl (callbackArgs last tail) ∧
    Execution p policy inner (Machine.frame handler (callbackArgs last tail)) [] before state (.fault why) after k

private theorem erase (s : Slots) (v : Option Value) : (s.set! 0 v).set! 0 none = s.set! 0 none := by
  simp [Array.set!_eq_setIfInBounds]

private theorem latest (calls : Invocations p policy inner d handler args m h trace last mem k) :
    last.size = args.size ∧ last.set! 0 none = args.set! 0 none := by
  induction calls with
  | finish => exact ⟨rfl,rfl⟩
  | call _ _ _ _ _ ih => exact ⟨by simpa using ih.1,ih.2.trans (erase _ _)⟩

theorem Faulted.balance (calls : Faulted p policy inner d handler args m h why after k)
    (cert : Composition.Certificate src p handler.decl.name true) (called : Callback p d handler)
    (receiver : receiverOnly p.records handler.decl = true) (nested : Accounted p inner)
    (inside : 0 < args.size) (funded : Asset.capacity.frame args ≤ m.held) :
    Balance (fun a => a.frame args) m (fun a => a.frame (args.set! 0 none)) after := by
  obtain ⟨_,last,_,_,_,prior,_,input,ran⟩ := calls
  have first := prior.balance cert called.found receiver nested inside funded
  have shape := latest prior
  have final := callback_stop cert called.found receiver nested input (by rw [shape.1]; exact inside) (first.funded funded) ran
  simp only [Provider.receiver,shape.2] at final
  exact first.trans final

def Witness (src : Program) {p : Checked} (req : Replay.Request p f) (policy : RunPolicy) (inner : Oracle σ)
    (m : Memory) (h : σ) (why : String) (after : Memory) (k : σ) :=
  ∃ handler, Callback p req.callee.decl handler ∧ Nonempty (Composition.Certificate src p handler.decl.name true) ∧
    receiverOnly p.records handler.decl = true ∧ Faulted p policy inner req.callee.decl handler req.values m h why after k

def Bound (s : Service σ) (src : Program) (p : Checked) (policy : RunPolicy) (inner : Oracle σ)
    (q : CheckedProc) (args : Slots) (init : Memory) (before : σ) :=
  ∀ {f stack} (req : Replay.Request p f) m h why after k,
    Prefix p policy s.ordinary.oracle q args init before f stack m h →
    s req.callee.decl req.values m h = .ok (.fault why,after,k) → Witness src req policy inner m h why after k

end Vive.Core.Reference.Provider.Synchronous
