-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Walk

/-! Discharge the refusal edge of an owner word access on any visit
of the procedure. Infer preserved extents across local calls. The supply can return
arbitrary provider outputs. -/
namespace Vive.Core.Optimizer.DeadEdge
open Reference Elision
variable {q : CheckedProc}

def frames (g : Checked) (q : CheckedProc) := Frames.prepare (CallFrame.bodies g) {} q

private theorem supplied : Frames.Supplied g (frames g q) grant := by
  unfold frames Frames.prepare
  refine ⟨?_,Frames.authorized⟩
  change InputPlan.Held g {} grant
  constructor <;> simp [InputPlan.Agrees,InputPlan.Retained]

private theorem safe (cert : Sites q (frames g q)) (path : Provider.History g policy grant q start pc s)
    (shape : q.decl.slots.length ≤ start.size) (selected : cert.pcs.contains pc)
    (code : q.code[pc]?.bind Access.atInstr = some a)
    (idx : readArg s a.index = .ok j) (size : extent s a.owner = n) : j.toNat+a.width ≤ n := by
  obtain ⟨c,admitted⟩ := cert.checked pc a selected code
  exact c.safe_at (Certificate.supplied supplied path shape c) admitted idx size

private theorem length (r : readWords s i = .ok words) : extent s i = words.size := by
  have measured := readLength_of_readWords r
  obtain ⟨raw,live,tail⟩ := Result.bind_ok r
  have present : s[i]?.join = some raw := by
    unfold liveAt at live
    cases e : s[i]?.join <;> rw [e] at live <;> cases live; rfl
  unfold extent
  rw [present]
  cases raw <;> first | contradiction | simp [Loops.Incoming.length,measured,Except.toOption]

theorem load (cert : Sites q (frames g q)) (path : Provider.History g policy grant q start pc s)
    (shape : q.decl.slots.length ≤ start.size) (selected : cert.pcs.contains pc)
    (site : q.code[pc]? = some (.step (.load d i x) y n)) (ran : runOp policy s m (.load d i x) = .ok out) :
    out.ok = true := by
  obtain ⟨words,r,tail⟩ := Result.bind_ok ran
  obtain ⟨j,idx,out_⟩ := Result.bind_ok tail
  let a := Access.mk .words i x 1
  have found : q.code[pc]?.bind Access.atInstr = some a := by rw [site]; rfl
  have inside := safe cert path shape selected found idx (length r)
  change j.toNat + 1 ≤ words.size at inside
  have hit := getElem?_pos words j.toNat (show j.toNat < words.size by omega)
  simp [runOp,r,idx,bind,Except.bind,hit,pure,Except.pure] at ran
  rw [← ran]

theorem store (cert : Sites q (frames g q)) (path : Provider.History g policy grant q start pc s)
    (shape : q.decl.slots.length ≤ start.size) (selected : cert.pcs.contains pc)
    (site : q.code[pc]? = some (.step (.store i x v) y n)) (ran : runOp policy s m (.store i x v) = .ok out) :
    out.ok = true := by
  obtain ⟨raw,r,tail⟩ := Result.bind_ok ran
  cases raw <;> try contradiction
  rename_i id words
  obtain ⟨j,idx,tail⟩ := Result.bind_ok tail
  obtain ⟨val,value,out_⟩ := Result.bind_ok tail
  have source : readWords s i = .ok words.toSubarray := by simp [readWords,r,bind,Except.bind,pure,Except.pure]
  let a := Access.mk .words i x 1
  have found : q.code[pc]?.bind Access.atInstr = some a := by rw [site]; rfl
  have inside := safe cert path shape selected found idx (length source)
  have fit : j.toNat < words.size := by simp [a,Array.toSubarray,Subarray.size] at inside; omega
  simp [runOp,r,idx,value,bind,Except.bind,show ¬ j.toNat ≥ words.size by omega,pure,Except.pure] at ran
  rw [← ran]

end Vive.Core.Optimizer.DeadEdge
