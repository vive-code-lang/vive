-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Interactions

namespace Vive.Compiler.Correspondence.Lexical
open Vive.Core Reference

open Region.Reference
namespace Launch

private def mode (admit : Bool) : Option Row := if admit then some [] else none
private def cases_ : List (Option Row) := [none,some []]
private def next (s : State) (yes no : Nat) (r : Option Row) := Node.here (if r.isSome then yes else no) (s.reply [] [] r)
private def target (yes no : Nat) (grant : Bool) := Site.here (if grant then yes else no)

private theorem received {s : State} {q : CheckedProc} (h : s.Valid v slots q.decl.slots.length) (bit : Bool) :
    receipt q cases_ (next s yes no) v (Task.answer bit) world ((target yes no bit).pack q slots world) := by
  have fit : fitsReply (mode bit) (Task.answer bit) := by cases bit <;> simp [mode,Task.answer,fitsReply,Row.holds]
  refine ⟨mode bit,by cases bit <;> simp [mode,cases_],fit,slots,h.receive fit,?_⟩
  cases bit <;> rfl

variable (g n : String) (w : Worker) (pc : Nat) (s : State) (tasks : w.imports.tasks)

def ordinary (local_ : w.imports.arbiter = none)
    (site : w.proc.code[pc]? = some (.step (w.imports.denials.gate g n) yes no)) : Interaction w pc s (.launch g n) [] := by
  refine ⟨cases_,next s yes no,?_⟩
  intro σ α oracle k meaning p policy calls v slots world post cost probe a valid cont
  let grant := w.imports.denials.allow policy g n
  let dest := target yes no grant
  have reply {x y} : meaning ⟨.launch g n,[],x⟩ world y ↔ x = Task.answer grant ∧ y = world := by
    rw [a.launch tasks,local_]; rfl
  have h : Machine.advance p policy ⟨w.proc,pc,slots⟩ [] world.1 = .ok (dest.target w.proc slots world.1) := by
    unfold Denials.gate at site
    split at site <;> rename_i mask <;> cases h : policy.admitParallel <;>
      simp [Machine.advance,site,runOp,dest,target,grant,Denials.allow,mask,denyOp,readArg,IR.Cmp.eval,
        h,Site.target,bind,Except.bind,pure,Except.pure]
  have non : ¬probe.wanted (.launch g n) [] world := by simp [a.signals.launch,SmallStep.Probe.gate,local_]
  have signal := iff_of_false non (SmallStep.quiet (goal := probe.raised) (state := world.2) h dest.zero)
  refine Follows.ask (P := receipt w.proc cases_ (next s yes no) v) (k := k) signal .launch (fun e => e) ?_ ?_ cont
  · intro val t accepted
    obtain ⟨rfl,rfl⟩ := reply.mp accepted
    exact ⟨_,Local.direct (.ordinary h) dest.zero,received valid grant⟩
  · intro tr out step
    obtain ⟨rfl,rfl⟩ := Local.unique h dest.zero step
    exact ⟨rfl,_,_,reply.mpr ⟨rfl,rfl⟩,received valid grant⟩

def controlled (name : w.imports.arbiter = some key)
    (site : w.proc.code[pc]? = some (.step (.call key types [] []) yes no)) : Interaction w pc s (.launch g n) [] := by
  refine ⟨cases_,next s yes no,?_⟩
  intro σ α oracle k meaning p policy calls v slots world post cost probe agree valid cont
  have allowed {x y} : meaning ⟨.launch g n,[],x⟩ world y ↔
      ∃ out, oracle (.external key) #[] world.1 world.2 out y.2 ∧ x = Task.answer out.ok ∧ y.1 = out.mem := by
    rw [agree.launch tasks,name]; rfl
  obtain ⟨q,found,native⟩ := agree.controller name
  let f := Machine.Frame.mk w.proc pc slots
  have loc : f.proc.code[f.pc]? = some (.step (.call key types [] []) yes no) := site
  have prepared : prepareCall f.slots [] [] = .ok (some (#[],[])) := rfl
  have at_ : probe.wanted (.launch g n) [] world ↔ probe.raised key #[] world := by simp [agree.signals.launch,SmallStep.Probe.gate,name]
  have signal := at_.trans (SmallStep.raised_here loc prepared).symm
  refine Follows.ask (P := receipt w.proc cases_ (next s yes no) v) (k := k) signal .launch (fun e => e) ?_ ?_ cont
  · rintro val ⟨m,z⟩ accepted
    obtain ⟨out,answer,rfl,rfl⟩ := allowed.mp accepted
    have called := Invoked.external (calls := calls) found native answer
    exact ⟨_,called.step loc prepared,received valid out.ok⟩
  · intro tr end_ step
    obtain ⟨rfl,_,_,run,rfl⟩ := Region.Reference.invoked loc prepared step
    cases run with
    | internal selected local_ _ => cases Except.ok.inj (selected.symm.trans found); rw [native] at local_; cases local_
    | external selected leaf reply =>
      cases Except.ok.inj (selected.symm.trans found)
      cases Option.some.inj (native.symm.trans leaf)
      exact ⟨rfl,_,_,allowed.mpr ⟨_,reply,rfl,rfl⟩,received valid _⟩

def read (g n : String) (w : Worker) (pc : Nat) (s : State) (ts : Terms) : Result (Interaction w pc s (.launch g n) ts) :=
  if tasks : w.imports.tasks then
    match site : w.proc.code[pc]?,ts with
    | some (.step .joinStart ..),[] =>
      if h : w.imports.arbiter = none ∧ (g,n) ∉ w.imports.denials then
        .ok (ordinary g n w pc s tasks h.1 (by simpa [Denials.gate,h.2] using site))
      else .error "unexpected launch decision"
    | some (.step (.cmp .eq (.lit 0) (.lit 1)) ..),[] =>
      if h : w.imports.arbiter = none ∧ (g,n) ∈ w.imports.denials then
        .ok (ordinary g n w pc s tasks h.1 (by simpa [Denials.gate,h.2,denyOp] using site))
      else .error "unexpected launch denial"
    | some (.step (.call key _ [] []) ..),[] =>
      if h : w.imports.arbiter = some key then .ok (controlled g n w pc s tasks h site)
      else .error "unexpected launch provider"
    | _,_ => .error "expected a task admission"
  else .error "unexpected task request"

end Launch

end Vive.Compiler.Correspondence.Lexical
