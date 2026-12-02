-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Destination.Interleaving

/-! Lift actual local steps, whole helper calls and returns into the
    interleaved schedule. Unpassed calls use the same restoration rule. -/
namespace Vive.Core.Destination.Worker
open Reference

variable {id : Nat} {f : Cursor} {issuer : Profile}

theorem Schedule.jump (path : Schedule id n workers actors fills cells) (cur : workers who = some f)
    (checked : f.profile.accepts child gives = true)
    (ins : f.frame.proc.code[f.frame.pc]? = some (.jump target)) :
    Schedule id n (place workers who (some (f.next target f.frame.slots))) actors fills cells :=
  path.localStep cur (.jump ins) (beq_iff_eq.mp (Profile.atPC checked ins))

theorem Schedule.primitive (path : Schedule id n workers actors fills cells)
    (cur : workers who = some f) (checked : f.profile.accepts child gives = true)
    (ins : f.frame.proc.code[f.frame.pc]? = some (.step op yes no)) (small : localOp op = true)
    (ran : Machine.advance program policy f.frame stack m = .ok (.next g rest mem)) :
    mem = m ∧ Schedule id n (place workers who (some ⟨g,f.regs⟩)) actors fills cells := by
  have atPC := Profile.atPC checked ins
  have plain : f.profile.plain f.frame.pc op yes no = true := by
    cases op <;> try contradiction
    all_goals exact atPC
  have raw : (do
      let out ← runOp policy f.frame.slots m op
      return Machine.Next.next (f.next (if out.ok then yes else no) out.slots).frame stack out.mem)
      = .ok (.next g rest mem) := by
    cases op <;> try contradiction
    all_goals simpa [Machine.advance,ins,Cursor.next] using ran
  obtain ⟨out,step,done⟩ := Result.bind_ok raw
  cases Except.ok.inj done
  obtain ⟨kept,edge⟩ := Profile.keeps plain out.ok
  exact ⟨local_memory small step,path.localStep cur (.op ins small kept step) edge⟩

/-- The synchronization provider or isolated task may supply any ordinary
    result. Restoring its registers cannot overwrite the reserved index. -/
theorem Schedule.unpassed (path : Schedule id n workers actors fills cells) (cur : workers who = some f)
    (ins : f.frame.proc.code[f.frame.pc]? = some (.step (.call name types args []) yes no))
    (plain : f.profile.plain f.frame.pc (.call name types args []) yes no = true)
    (ok : Bool) (returned : Slots) :
    Schedule id n (place workers who (some (resume f args returned (if ok then yes else no)))) actors fills cells := by
  obtain ⟨kept,edge⟩ := Profile.keeps plain ok
  exact path.localStep cur (.call ins kept ok returned) edge

abbrev saved (f : Cursor) (args : List Nat) (yes no : Nat) : Machine.Continuation :=
  ⟨{f.frame with slots := moveArgs f.frame.slots args},args,[],yes,no⟩

theorem Schedule.invoke (path : Schedule id n workers actors fills cells) (cur : workers who = some f)
    (ins : f.frame.proc.code[f.frame.pc]? = some (.step (.call name types args []) yes no))
    (toIssuer : f.profile.handoff issuer f.frame.pc name args yes no = true)
    (resolved : Machine.findProc program name = .ok issuer.proc)
    (body : issuer.proc.decl.nativeLeaf.isSome = false) :
    let g := enter f issuer.proc issuer.regs args
    Machine.advance program policy f.frame stack mem = .ok (.next g.frame (saved f args yes no :: stack) mem) ∧
    Schedule id n (place workers who (some g)) actors fills cells := by
  constructor
  · simp [Machine.advance,ins,prepare_empty,resolved,body,bind,Except.bind,pure,Except.pure,enter,saved]
  simp only [Profile.handoff,Bool.and_eq_true,beq_iff_eq] at toIssuer
  obtain ⟨⟨⟨⟨name,binds⟩,edge⟩,_⟩,_⟩ := toIssuer
  rw [← name] at ins
  exact path.localStep cur (.enter ins binds) edge

/-- The current memory may include any number of intervening steps by
    other workers. Return installs the current helper's values in the
    waiting caller and leaves shared memory alone. -/
theorem Schedule.returned {caller : Cursor} (path : Schedule id n workers actors fills cells)
    (cur : workers who = some f) (waiting : Valid id caller)
    (ins : caller.frame.proc.code[caller.frame.pc]? = some (.step (.call name types args []) yes no))
    (toIssuer : caller.profile.handoff f.profile caller.frame.pc name args yes no = true)
    (checked : f.profile.accepts child true = true)
    (ret : f.frame.proc.code[f.frame.pc]? = some (.ret ok)) :
    let g := resume caller args f.frame.slots (if ok then yes else no)
    Machine.advance program policy f.frame (saved caller args yes no :: stack) mem = .ok (.next g.frame stack mem) ∧
    Schedule id n (place workers who (some g)) actors fills cells := by
  constructor
  · simp [Machine.advance,ret,restoreParents,pure,Except.pure,resume,saved,Cursor.next]
  obtain ⟨name,binds,_,edge⟩ := Profile.transfers toIssuer checked ret
  rw [← name] at ins
  exact path.localStep cur (.resume ins ret binds waiting.inside) edge

end Vive.Core.Destination.Worker
