-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Sound
import Vive.Core.Reference.FrameOccupancy.Operations
import Vive.Core.Reference.FrameOccupancy.Stack

namespace Vive.Core.Reference
open FrameOccupancy.Composition Machine

namespace Ownership

/-- The host must account for the frame actually passed to it. No
    ordinary instruction or return consults the oracle. -/
def Accounted (p : Checked) (oracle : Provider.Oracle σ) :=
  Provider.Supplies p oracle (Supply p.records) ∧
    ∀ name callee leaf, findProc p name = .ok callee → callee.decl.nativeLeaf = some leaf →
      ∀ values m state out final, oracle leaf values m state out final →
      Inputs p.records callee.decl values → Asset.capacity.frame values ≤ m.held → Step values m out

theorem Accounted.closed : Accounted p (@Provider.closed σ) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ h => h.elim,fun _ _ _ _ _ _ _ _ _ _ h => h.elim⟩

theorem same (cost : ∀ a, before a = after a) : Balance before m after m :=
  ⟨Nat.le_refl _,fun a => by rw [cost a]⟩

theorem Balance.extend (step : Balance s m t n) (saved : Asset → Nat) :
    Balance (fun a => s a + saved a) m (fun a => t a + saved a) n :=
  ⟨step.1, fun a => by have := step.2 a; dsimp only; omega⟩

theorem Capture.resume {frame : Frame} (cap : Capture rs d frame.slots xs actual parents)
    (done : Outputs rs d actual out.ok out.slots) (balanced : Step actual m out) :
    Balance (assets frame ks) m (assets (Provider.resume frame xs parents yes no out) ks) out.mem := by
  refine ⟨balanced.1,fun a => ?_⟩
  have returned := cap.returned a done
  have entered := cap.entered a
  have step := balanced.2 a
  simp only [Provider.resume,assets,returned]
  dsimp only at step
  omega

/-- If each issued owner was initially either live or previously
    released, the same dichotomy holds for every ID after the transfer. -/
theorem Balance.owner_count (h : Balance s m t n) (i : Nat)
    (initial : s (.owner i) + m.released.toList.count i = if i < m.owners then 1 else 0) :
    t (.owner i) + n.released.toList.count i = if i < n.owners then 1 else 0 := by
  have eq := h.2 (.owner i)
  simp only [Asset.held,Asset.released,initial] at eq
  omega

theorem Balance.heap (h : Balance s m t n) (initial : s .capacity = m.held) : t .capacity = n.held := by
  have eq := h.2 .capacity
  simp only [Asset.held,Asset.released,initial] at eq
  omega

end Ownership

namespace FrameOccupancy.Composition
open Ownership

theorem Certificate.primitive {root : CheckedProc} (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (current : Provider.Current p policy (Supply p.records) root (entrySlots root args) f stack)
    (site : f.proc.code[f.pc]? = some (.step op yes no)) (funds : Asset.capacity.frame f.slots ≤ m.held)
    (raw : runOp policy f.slots m op = .ok out) : Ownership.Step f.slots m out := by
  obtain ⟨rows,_,_,checked,_,seen,rule⟩ := cert.operation resolved inputs current site (by
    intro _ _ _ _ eq; subst op; cases raw)
  obtain ⟨_,_,checked',_,guard⟩ := cert.transfers resolved inputs current site
  cases Except.ok.inj (checked'.symm.trans checked)
  exact (primitive_sound seen raw rule).cost ⟨guard,funds⟩

private theorem byName {p : Checked} (found : p.procs.find? (·.decl.name == name) = some callee) :
    findProc p name = .ok callee := by simp [findProc,Checked.findProc?_eq,found]

private theorem Certificate.ret {root : CheckedProc} (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (current : Provider.Current p policy (Supply p.records) root (entrySlots root args) f (k::stack))
    (site : f.proc.code[f.pc]? = some (.ret ok)) (a : Asset) :
    a.frame (restoreArgs k.caller.slots k.args (restoreParents k.parents f.slots)) =
      a.frame k.caller.slots + a.frame f.slots := by
  obtain ⟨proc,pc,slots⟩ := f
  obtain ⟨_,saved,path⟩ := current
  cases saved with
  | @push outerProc start ks callerPC before target types xs ws yes no actual parents callee
      outer prior instr prepared found ordinary =>
    have now : Provider.Current p policy (Supply p.records) root (entrySlots root args)
      ⟨outerProc,callerPC,before⟩ stack := ⟨_,outer,prior⟩
    have lookup : p.findProc? target = some proc := by simpa using found
    have capture := cert.called resolved inputs now instr (byName found) prepared
    obtain ⟨child⟩ := cert.forChild resolved inputs now instr lookup ordinary
    exact capture.returned a (suppliedReturn child lookup capture.typed path site)

/-- One real instruction preserves each allocated identity and capacity
    across the current and suspended frames, including fault unwind. -/
theorem Certificate.balance {root : CheckedProc} (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (current : Provider.Current p policy (Supply p.records) root (entrySlots root args) f stack)
    (funds : assets f stack .capacity ≤ m.held) (host : Accounted p oracle)
    (stepped : Provider.Step p policy oracle f stack m hostState next final) :
    Balance (assets f stack) m (remaining next) (memory next) := by
  have active : Asset.capacity.frame f.slots ≤ m.held := by unfold assets at funds; omega
  cases stepped with
  | foreign call =>
    cases call with
    | dispatch site prepared found native ran =>
      have capture := cert.called resolved inputs current site found prepared
      have typed := host.1 _ _ _ found native _ _ _ _ _ ran capture.typed
      have cost := capture.entered .capacity
      exact capture.resume typed (host.2 _ _ _ found native _ _ _ _ _ ran capture.typed (by omega))
  | ordinary step =>
    cases InstructionStep.observed step with
    | fault site => exact fault site funds step
    | jump | refused => exact same (fun _ => rfl)
    | op site raw =>
      have kept := cert.primitive resolved inputs current site active raw
      exact Balance.extend kept (fun a => weight (fun k => a.frame k.caller.slots) stack)
    | call site prepared found ordinary =>
      have capture := cert.called resolved inputs current site (byName found) prepared
      apply same
      intro a
      have split := capture.entered a
      simp only [remaining,assets,weight.cons,frame,Asset.entry]
      omega
    | ret site =>
      cases stack with
      | nil => exact same (fun _ => rfl)
      | cons k rest =>
        apply same
        intro a
        have joined := cert.ret resolved inputs current site a
        simp only [remaining,assets,weight.cons,joined]
        omega

theorem Certificate.execute {result : Stop} {root : CheckedProc} (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (current : Provider.Current p policy (Supply p.records) root (entrySlots root args) f stack)
    (funds : assets f stack .capacity ≤ m.held) (host : Accounted p oracle)
    (ran : Provider.Execution p policy oracle f stack m hostState result after final) :
    Balance (assets f stack) m (remaining (.stop result after)) after := by
  induction ran with
  | stop last => exact cert.balance resolved inputs current funds host last
  | next step _ ih =>
    have first := cert.balance resolved inputs current funds host step
    exact first.trans (ih (step.valid host.1 current) (first.funded funds))

theorem Certificate.owners {result : Stop} {root : CheckedProc} (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some root) (inputs : Inputs p.records root.decl args)
    (funds : Asset.capacity.frame args ≤ m.held)
    (ran : Machine.exec p policy fuel (frame root args) [] m = .ok (result,after)) :
    Balance (fun a => a.frame args) m (remaining (.stop result after)) after := by
  have initial : assets (frame root args) [] = fun a => a.frame args :=
    funext fun a => a.entry root args
  rw [← initial]
  exact cert.execute resolved inputs ⟨_,.root,.entry⟩ (by rw [initial]; exact funds) Accounted.closed
    (Provider.Execution.of_exec (host := ()) ran)

end FrameOccupancy.Composition
end Vive.Core.Reference
