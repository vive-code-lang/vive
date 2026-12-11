-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallStep
import Vive.Core.Reference.Interleaving.DataStep
import Vive.Core.Reference.Interleaving.Waiting.Network.Moves

/-! Soundness of the projected control edges for ordinary data
    instructions, including preflight, allocation and call return. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Scheduler (Activation Task World)

variable {p : Checked} {a : Activation} {w : World}

abbrev Follows (p : Checked) (a : Activation) (w : World) (ins : Instr) (t : Task) (v : World) :=
  state t v ∈ edges p a.frame.proc a.frame.pc a.held.2.1 (stack a.stack a.saved) (signals w.protocols) ins

private theorem call (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Follows p a w (.step (.call name ts xs ws) y n) t v := by
  cases frame_call site ran with
  | refused prep =>
    have nonempty : ws.isEmpty = false := by simpa using refusedWindow prep
    simp [Follows,edges,state,cursor,ordinary,nonempty]
  | entered _ child _ parts =>
    simp only [Follows,edges]
    apply List.mem_append_right
    simp only [enter,Authority.find_proc child,splitReader parts,bind,Option.bind,Option.pure_def]
    exact List.mem_cons_self

private theorem ret (site : a.frame.proc.code[a.frame.pc]? = some (.ret b))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Follows p a w (.ret b) t v := by
  cases frame_return site ran with
  | returned ks => simp [Follows,ks,edges,state,cursor,stack,exit]
  | @resumed _ _ head _ _ ks saved joined =>
    cases done_ : head.tail <;> simp [Follows,state,cursor,ks,saved,edges,stack,exit,joinReader joined,done_]

private theorem simple (plain : Authority.plain op) :
    edges p q pc reader ks s (.step op y n) =
      [ordinary q.decl.name reader ks s y,ordinary q.decl.name reader ks s n] := by
  cases op <;> first | rfl | contradiction

theorem choice {a : Activation} (plain : Authority.plain op) (b : Bool) :
    ordinary a.frame.proc.decl.name a.held.2.1 (stack a.stack a.saved) (signals w.protocols) (if b then y else n) ∈
      edges p a.frame.proc a.frame.pc a.held.2.1 (stack a.stack a.saved) (signals w.protocols) (.step op y n) := by
  rw [simple plain]; cases b <;> simp

private theorem data (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) (plain : Authority.plain op)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Follows p a w (.step op y n) t v := by
  cases frame_data site (Authority.plain_no_call plain) ran with
  | denied _ _ => exact choice (p := p) (a := a) (w := w) plain false
  | applied _ _ => exact choice (p := p) (a := a) (w := w) plain _

theorem serial (site : a.frame.proc.code[a.frame.pc]? = some ins) (inside : Authority.serial ins)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Follows p a w ins t v := by
  cases ins with
  | ret => exact ret site ran
  | step op y n =>
    by_cases regular : Authority.plain op
    · exact data site regular ran
    unfold Authority.plain at regular
    split at regular <;> first | contradiction | exact call site ran
  | fault | jump =>
    simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
    cases ran
    exact List.mem_cons_self

end Vive.Core.Reference.Interleaving.Waiting.Network
