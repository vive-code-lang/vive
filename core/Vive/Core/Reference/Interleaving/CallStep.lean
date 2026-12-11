-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Launch

namespace Vive.Core.Reference.Interleaving
open Scheduler (Task World Activation)

theorem refusedWindow (refused : prepareCall slots xs ws = .ok none) : (!ws.isEmpty) = true := by
  cases ws <;> first | rfl | rw [prepare_empty] at refused; cases refused

/-- A refused window stays in the caller. Entry parks both the value
    continuation and the grant and bank receipt for the same call. -/
inductive CallStep (p : Checked) (a : Activation) (w : World) (name : String)
    (xs : List Nat) (ws : List CallWindow) (yes no : Nat) : Task × World → Prop where
  | refused (prep : prepareCall a.frame.slots xs ws = .ok none) :
      CallStep p a w name xs ws yes no (.active {a with frame := {a.frame with pc := no}},w)
  | entered (prep : prepareCall a.frame.slots xs ws = .ok (some (args,parents)))
      (found : Machine.findProc p name = .ok f) (ordinary : f.decl.nativeLeaf.isSome = false)
      (grants : Scheduler.partition (Capabilities.callCut a.frame.proc a.frame.pc f.decl) a.held = .ok (pass,keep)) :
      CallStep p a w name xs ws yes no
        (let (banks,next) := Scheduler.privateBanks w (gatherArgs a.banks xs) f.decl.locals.length
         let k := Machine.Continuation.mk {a.frame with slots := moveArgs a.frame.slots xs} xs parents yes no
         let receipt := Scheduler.Saved.mk (Capabilities.callCut a.frame.proc a.frame.pc f.decl)
           keep a.banks xs a.frame.proc.decl.body[a.frame.pc]!.tailCall
         (.active ⟨Machine.frame f args,k :: a.stack,pass,banks,receipt :: a.saved⟩,next))

theorem frame_call (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) yes no))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok out) : CallStep p a w name xs ws yes no out := by
  simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
  obtain ⟨_,enter,ran⟩ := Result.bind_ok ran
  obtain ⟨choice,prep,more⟩ := Result.bind_ok enter
  cases choice with
  | none =>
    cases more
    simp only [refusedWindow prep,beq_self_eq_true,Bool.and_self,↓reduceIte,pure_bind] at ran
    cases ran
    exact .refused prep
  | some pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨_,found,more⟩ := Result.bind_ok more
    split at more <;> try contradiction
    rename_i ordinary
    cases more
    simp only [List.length_cons,Nat.add_one_ne_self,beq_iff_eq,Bool.and_eq_true,and_false,if_false,pure_bind] at ran
    obtain ⟨⟨_,_⟩,parts,ran⟩ := Result.bind_ok ran
    cases ran
    exact .entered prep found (by simpa using ordinary) parts

theorem CallStep.runs (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) yes no))
    (step : CallStep p a w name xs ws yes no out) : Scheduler.advanceFrame p cfg policy a w = .ok out := by
  cases step with
  | refused prep =>
    simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,prep,
      bind,Except.bind,pure,Except.pure,refusedWindow prep,beq_self_eq_true,Bool.and_self,↓reduceIte]
  | entered prep found ordinary grants =>
    simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,prep,found,ordinary,
      List.length_cons,Nat.add_one_ne_self,beq_iff_eq,Bool.and_eq_true,and_false,Bool.false_eq_true,if_false,
      bind,Except.bind,pure,Except.pure,Machine.frame,grants]

/-- Returning to a caller restores its windows and bank positions.
    Tail calls keep the callee's last received value and status alongside
    the rejoined ownership. -/
inductive ReturnStep (a : Activation) (w : World) (ok : Bool) : Task × World → Prop where
  | returned (root : a.stack = []) :
      ReturnStep a w ok (.returned (.returned ok a.frame.slots) a.held a.banks,w)
  | resumed (stack : a.stack = k :: ks) (saved : a.saved = s :: ss)
      (grants : Scheduler.rejoin s.cut a.held s.held = .ok joined) :
      ReturnStep a w ok
        (let slots := restoreArgs k.caller.slots k.args (restoreParents k.parents a.frame.slots)
         let held := if s.tail then ((joined.1.1,{a.held.1.2 with owned := joined.1.2.owned}),joined.2) else joined
         (.active ⟨{k.caller with pc := if ok then k.yes else k.no,slots},ks,
           held,restoreArgs s.banks s.actuals a.banks,ss⟩,w))

theorem frame_return (site : a.frame.proc.code[a.frame.pc]? = some (.ret ok))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok out) : ReturnStep a w ok out := by
  simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
  cases ks : a.stack <;> simp only [ks,pure_bind] at ran
  · cases ran; exact .returned ks
  cases saved : a.saved <;> simp only [saved] at ran
  · contradiction
  obtain ⟨_,joined,ran⟩ := Result.bind_ok ran
  cases ran
  exact .resumed ks saved joined

theorem ReturnStep.runs (site : a.frame.proc.code[a.frame.pc]? = some (.ret ok))
    (step : ReturnStep a w ok out) : Scheduler.advanceFrame p cfg policy a w = .ok out := by
  cases step with
  | returned root =>
    simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,root,pure_bind]
    rfl
  | resumed stack saved grants =>
    simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,stack,saved,grants,
      bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference.Interleaving
