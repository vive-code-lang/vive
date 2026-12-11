-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Chain

/-! Launch both worker frames from the original caller, then park
it with the passed arguments vacated. Denial follows the original
refusal edge. Both grants and allocations cross the same boundaries. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {c d : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Mask}
variable {args : List Nat} {ok : Bool} {cut : Standard.Cut} {kept : Standard.Local}
variable {u : Slots} {l r : Rows} {tail : Bool}
variable {f : Parallel.Site} {c' d' : CheckedProc}

def childFrame (proc : CheckedProc) (xs : List Nat) (s : Slots) (h : Standard.Local) (bs : Rows) :=
  Task.active (atFrame proc 0 (entrySlots proc (gatherArgs s xs)) h bs)

def spawned (a : Context) (pc : Nat) (s : Slots) (held : Standard.Local) (ls : Rows) (w : World) (f : Parallel.Site)
    (one two : CheckedProc) (cut : Standard.Cut) (first second : Standard.Local) : Process :=
  let (lb,mid) := privateBanks w (gatherArgs ls f.left.slots) one.decl.locals.length
  let (rb,last) := privateBanks mid (gatherArgs ls f.right.slots) two.decl.locals.length
  some (.joining (parked a pc s held ls f) f cut (childFrame one f.left.slots s first lb)
    (childFrame two f.right.slots s second rb),last)

abbrev declined (a : Context) (pc : Nat) (policy : RunPolicy) := !policy.admitParallel && !a.proc.decl.body[pc]!.totalFork

theorem fork_tick (gate : a.proc.code[pc]? = some (.step .joinStart y n))
    (site : Parallel.site a.proc pc = .ok f) (left : p.findProc? f.left.name = some c) (right : p.findProc? f.right.name = some d) :
    tick p cfg policy i (state a pc s held ls w) =
      if declined a pc policy then state a n s held ls w
      else
        let cut := Capabilities.forkCut a.proc f c.decl d.decl
        (partition cut held).toOption.bind fun (lh,rh) => spawned a pc s held ls w f c d cut lh rh := by
  rw [active_tick]
  simp only [atFrame,Scheduler.active,hit gate,declined]
  split
  · rfl
  · simp only [site,Machine.findProc,left,right,Machine.frame,bind,Except.bind,pure,Except.pure]
    cases partition _ _ <;> rfl

private theorem Callee.launched (worker : Callee p q env (name,xs.length)) (bound : Binding env b.proc pc full name xs)
    (old : Match env policy a.proc b.proc pc full s ls rs) :
    Tree env policy (some name)
      (childFrame worker.before xs s held (privateBanks w (gatherArgs ls xs) worker.before.decl.locals.length).1)
      (childFrame worker.after xs s held (privateBanks w (gatherArgs rs xs) worker.before.decl.locals.length).1) := by
  have eq : due true worker.after = some name := by simp [due,Methods.bound,worker.label]
  rw [←eq]
  simp only [childFrame,←Correspondence.Link.entrySlots_eq worker.accepted.layout]
  exact .next (.root worker.accepted) (old.enter (worker.incoming bound) (worker.installed bound old) worker.accepted.layout worker.arity)

theorem Chain.launch (path : Chain env policy base inner a b) (links : Linked p q env)
    (current : Match env policy a.proc b.proc pc full s ls rs)
    (start_ : a.proc.code[pc]? = some ins) (end_ : b.proc.code[pc]? = some out)
    (fork : Fork env a.proc b.proc pc full ins out) :
    Couple env policy base (tick p cfg policy i (state a pc s held ls w)) (tick q cfg policy j (state b pc s held rs w)) := by
  unfold Fork at fork
  split at fork <;> try contradiction
  split at fork <;> try contradiction
  rename_i f g site₁ site₂
  obtain ⟨fixed,rfl,same,total,grant,passed⟩ := fork
  obtain ⟨one⟩ := links _ passed.1.1
  obtain ⟨two⟩ := links _ passed.2.1
  have lhs := one.accepted.layout
  have rhs := two.accepted.layout
  have cut : Capabilities.forkCut a.proc f one.before.decl two.before.decl =
      Capabilities.forkCut b.proc g one.after.decl two.after.decl := by
    simp only [Capabilities.forkCut,Correspondence.Scheduling.metadata_eq,grant,lhs.2.2.2.1,rhs.2.2.2.1]
  have parity : declined a pc policy = declined b pc policy := by
    simp only [declined,Correspondence.Scheduling.metadata_eq,total]
  have src₁ : p.findProc? f.left.name = some one.before := by rw [same.1.1]; exact one.source
  have src₂ : p.findProc? f.right.name = some two.before := by rw [same.2.1.1]; exact two.source
  rw [fork_tick start_ site₁ src₁ src₂,fork_tick end_ site₂ one.target two.target,parity,cut]
  split
  · rename_i why
    have no : b.proc.decl.body[pc]!.totalFork = false := by simpa using (Bool.and_eq_true_iff.mp why).2
    exact .tree (.next path (current.keep (current.seen.denied end_ fixed no) rfl (.denied end_ .join) rfl rfl))
  dsimp only
  cases (partition _ _).toOption with
  | none => exact .error
  | some pair =>
    obtain ⟨hl,hr⟩ := pair
    have parked_ : parked a pc s held ls f = parked a pc s held ls g := by simp only [parked,same.1.2,same.2.1.2]
    simp only [Option.bind,spawned,←locals lhs,←locals rhs,parked_,same.1.2,same.2.1.2]
    apply Couple.tree
    exact .fork fixed path current site₂ passed same (one.launched passed.1 current) (two.launched passed.2 current)

end Vive.Compiler.Optimization.Banks
