-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
  simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
  obtain ⟨_,enter_,ran⟩ := Result.bind_ok ran
  obtain ⟨choice,prep,more⟩ := Result.bind_ok enter_
  cases choice with
  | none =>
    cases more
    have nonempty : ws.isEmpty = false := by simpa using refusedWindow prep
    simp only [nonempty,Bool.not_false,beq_self_eq_true,Bool.and_self,↓reduceIte,pure_bind] at ran
    cases ran
    simp [Follows,edges,state,cursor,ordinary,nonempty]
  | some pair =>
    obtain ⟨_,parents⟩ := pair
    obtain ⟨_,child,more⟩ := Result.bind_ok more
    split at more <;> try contradiction
    cases more
    simp only [List.length_cons,Nat.add_one_ne_self,beq_iff_eq,Bool.and_eq_true,and_false,if_false,pure_bind] at ran
    obtain ⟨⟨_,_⟩,parts,ran⟩ := Result.bind_ok ran
    cases ran
    have pass := splitReader parts
    dsimp only [Machine.frame] at pass
    simp only [Follows,edges]
    apply List.mem_append_right
    simp only [enter,Authority.find_proc child,pass,bind,Option.bind,Option.pure_def]
    exact List.mem_cons_self

private theorem ret (site : a.frame.proc.code[a.frame.pc]? = some (.ret b))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Follows p a w (.ret b) t v := by
  simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
  cases ks : a.stack <;> simp only [ks,pure_bind] at ran
  · cases ran; simp [Follows,ks,edges,state,cursor,stack,exit]
  cases saved : a.saved <;> simp only [saved] at ran
  · contradiction
  rename_i head tail
  obtain ⟨_,joined,ran⟩ := Result.bind_ok ran
  cases ran
  have back := joinReader joined
  cases done_ : head.tail <;>
    simp [Follows,state,cursor,ks,saved,edges,stack,exit,back,done_]

private theorem simple (plain : Authority.plain op) :
    edges p q pc reader ks s (.step op y n) =
      [ordinary q.decl.name reader ks s y,ordinary q.decl.name reader ks s n] := by
  unfold edges
  dsimp only
  split <;> first | rfl | (rename_i eq; cases eq <;> first | rfl | contradiction)

theorem choice {a : Activation} (plain : Authority.plain op) (b : Bool) :
    ordinary a.frame.proc.decl.name a.held.2.1 (stack a.stack a.saved) (signals w.protocols) (if b then y else n) ∈
      edges p a.frame.proc a.frame.pc a.held.2.1 (stack a.stack a.saved) (signals w.protocols) (.step op y n) := by
  rw [simple plain]; cases b <;> simp

private theorem data (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) (plain : Authority.plain op)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Follows p a w (.step op y n) t v := by
  cases alloc : Scheduler.allocation? a.frame.proc.decl (.step op y n)
  case' some pair =>
    obtain ⟨i,no,issue⟩ := pair
    obtain ⟨rfl,_,kind⟩ := Authority.allocation alloc
    cases kind <;> try contradiction
    all_goals
      simp only [Scheduler.advanceFrame,hit site,alloc,pure_bind] at ran
      split at ran
      · cases ran; exact choice plain false
  case' none =>
    simp only [Scheduler.advanceFrame,hit site,alloc,pure_bind] at ran
  all_goals
    obtain ⟨_,step,done_⟩ := Result.bind_ok ran
    obtain ⟨out,_,rfl⟩ := Authority.data_step site plain step
    have edge := choice (p := p) (a := a) (w := w) (y := y) (n := n) plain out.ok
    clear ran step
    simp only [bind,Except.bind,pure,Except.pure] at done_
    repeat' first
      | solve | cases done_; exact edge
      | split at done_ <;> rename_i eq <;> try cases eq <;> try contradiction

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
