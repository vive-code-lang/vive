-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Delay

/-! Advance a pure instruction of a symbolic frame through the scheduler. The value operation is checked by the ordinary library reader; the scheduler may independently move its private banks. -/
namespace Vive.Core.Reference.Interleaving.Segments

open Scheduler (World Activation)
open Library.Adapter (Template Env)
variable {p : Checked} {W V I : Type} {env : Library.Adapter.World I W V} {a : Activation}

def simple : Op → Bool
  | .set .. | .cmp .. | .bin .. | .move .. | .drop .. | .pack .. | .unpack .. | .borrow .. | .clear ..
  | .init .. | .put .. | .take .. | .releaseEmpty ..
  | .endLoans .. | .caseOf .. | .inject .. | .scalar .. => true
  | _ => false

theorem local_ (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) (kind : simple op)
    (effect : runOp policy a.frame.slots w.memory op = .ok ⟨b,slots,mem⟩) :
    ∃ bs, Scheduler.active p cfg policy a w =
      .ok (.active {a with frame := {a.frame with pc := if b then y else n,slots},banks := bs},{w with memory := mem}) := by
  cases op <;> try contradiction
  all_goals simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,effect,bind,Except.bind,pure,Except.pure]
  split <;> exact ⟨_,rfl⟩

theorem simple_ordinary (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n)) (kind : simple op) : ordinary a := by
  unfold ordinary gate
  rw [site]
  cases op <;> first | rfl | contradiction

def Cursor.goto (c : Cursor p W V) (pc : Nat) (slots : Template W V) := {c with current := {c.current with pc,slots}}
def Cursor.code (c : Cursor p W V) := c.current.ref_.body.code[c.current.pc]?

theorem Cursor.instruction {c : Cursor p W V} (site : c.code = some ins) (ok : c.at e a) :
    a.frame.proc.code[a.frame.pc]? = some ins := by obtain ⟨_,_,_,rfl⟩ := ok; exact site

theorem tick_local {c : Cursor p W V} (site : c.code = some (.step op y n)) (kind : simple op)
    (out : Library.Adapter.Effect env op c.current.slots 0) (same : out.final = 0) :
    Leads env c (.active (c.goto (if out.ok then y else n) out.out)) 1 := by
  intro x a ok
  have here := Cursor.instruction site ok
  refine ⟨a,rfl,simple_ordinary here kind,?_⟩
  intro cfg w mem
  obtain ⟨b,s,kept,rfl⟩ := ok
  have eff := out.sound x
  dsimp only at eff
  rw [same,←mem] at eff
  obtain ⟨bs,taken⟩ := local_ (cfg := cfg) (p := p) here kind eff
  exact ⟨_,_,taken,mem,_,rfl,bs,s,kept,rfl⟩

theorem tick_jump {c : Cursor p W V} (site : c.code = some (.jump pc)) :
    Leads env c (.active (c.goto pc c.current.slots)) 1 := by
  intro x a ok
  have here := Cursor.instruction site ok
  refine ⟨a,rfl,by unfold ordinary gate; rw [here]; rfl,?_⟩
  intro cfg w mem
  have next : Scheduler.active p cfg (env x).policy a w = .ok (.active {a with frame := {a.frame with pc}},w) := by
    simp [Scheduler.active,Scheduler.advanceFrame,hit here,Machine.advance,here,bind,Except.bind,pure,Except.pure]
  obtain ⟨b,s,kept,rfl⟩ := ok
  exact ⟨_,_,next,mem,_,rfl,b,s,kept,rfl⟩

end Vive.Core.Reference.Interleaving.Segments
