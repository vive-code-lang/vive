-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Replay.Tree

/-! Both launched workers receive the same actual slots, grants and
bank identities. Their private slots can later differ. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference Scheduler
open Banks (Context state Rows atFrame parked keys)
variable {p q : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {names : Names}
variable {a b : Context} {k pc width i y n : Nat} {s t : Slots} {held : Standard.Local} {ls rs : Rows} {w : World}

private theorem launched (path : Chain p policy names width a b) (h : Live p policy a.proc b.proc pc s s ls rs)
    (worker : Scheduled.Worker p q names name) (count : worker.before.decl.args.length = xs.length)
    (ref : a.proc.code[k]? = some (.step (.call name ts xs []) y n)) :
    Tree p policy names xs.length
      (Banks.childFrame worker.before xs s held (privateBanks w (Banks.child ls xs) worker.before.decl.locals.length).1)
      (Banks.childFrame worker.after xs s held (privateBanks w (Banks.child rs xs) worker.before.decl.locals.length).1) := by
  have extent : (Banks.actuals s xs).size = worker.before.decl.args.length := by simp [Banks.actuals,count]
  have tags := Tags.callFrame path.member extent ref worker.source
  simp only [Banks.childFrame,←Correspondence.Link.entrySlots_eq worker.body.layout.1,←count]
  apply Tree.active (.root worker.member worker.body)
  exact ⟨Prior.begin_ extent tags,.entry,rfl,by simp [privateBanks,Banks.child_size,Proc.slots,count,Context.root],
    Banks.private_keys (Banks.child_keys h.banks)⟩

theorem launch (path : Chain p policy names width a b) (h : Live p policy a.proc b.proc pc s s ls rs)
    (left : a.proc.code[pc]? = some (.step .joinStart y n)) (right : b.proc.code[pc]? = some (.step .joinStart y n))
    (fork : Fork names a.proc b.proc pc) (links : Linked p q names) :
    One p q cfg policy names width i (.active (atFrame a pc s held ls)) (.active (atFrame b pc s held rs)) w := by
  change Sync p policy names width (Banks.tick p cfg policy i (state a pc s held ls w)) (Banks.tick q cfg policy i (state b pc s held rs w))
  unfold Fork at fork
  split at fork <;> try contradiction
  rename_i f g site₁ site₂
  obtain ⟨rfl,total,grant,arms⟩ := fork
  obtain ⟨one,nl⟩ := links _ arms.1
  obtain ⟨two,nr⟩ := links _ arms.2
  have lhs := one.body.layout.1
  have rhs := two.body.layout.1
  have cut : Capabilities.forkCut a.proc f one.before.decl two.before.decl =
      Capabilities.forkCut b.proc f one.after.decl two.after.decl := by
    simp only [Capabilities.forkCut,Correspondence.Scheduling.metadata_eq,grant,lhs.2.2.2.1,rhs.2.2.2.1]
  have parity : Banks.declined a pc policy = Banks.declined b pc policy := by
    simp only [Banks.declined,Correspondence.Scheduling.metadata_eq,total]
  rw [Banks.fork_tick left site₁ one.source two.source,Banks.fork_tick right site₂ one.target two.target,parity,cut]
  split
  · exact .next (.active path (h.keep (h.past.next (.denied left .join)) (h.here.taken right rfl false) rfl rfl rfl))
  dsimp only
  cases (partition _ _).toOption with
  | none => exact .error
  | some pair =>
    obtain ⟨hl,hr⟩ := pair
    simp only [Option.bind,Banks.spawned,←Banks.locals lhs,←Banks.locals rhs]
    obtain ⟨_,_,⟨_,l⟩,⟨_,r,_⟩⟩ := ParallelReturn.site_calls _ _ _ site₁
    exact .next (.joining path h site₁ site₂ (launched path h one nl l) (launched path h two nr r))

end Vive.Compiler.Optimization.Scheduled.Replay
