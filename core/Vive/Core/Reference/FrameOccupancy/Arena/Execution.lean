-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Access

namespace Vive.Core.Reference.Ownership.Arena
open Machine
open FrameOccupancy.Composition (Inputs)

variable {c : Certificate src p entry}

/-- A provider must respect the usual typed custody contract and may
    not change the ticket store. Its other state is unrestricted. -/
def Accounted (p : Checked) (oracle : Provider.Oracle σ) :=
  Ownership.Accounted p oracle ∧ ∀ leaf args m host out next, oracle leaf args m host out next → Unchanged m out.mem

theorem Current.step (current : Current c q input f stack) (world : Valid p.records tags m)
    (access : Requires tags f m) (funds : assets f stack .capacity ≤ m.held)
    (hosted : Accounted p oracle) (ran : Provider.Step p policy oracle f stack m host next after) :
    Ready c q input next ∧ Valid p.records tags (memory next) ∧ Balance (assets f stack) m (remaining next) (memory next) := by
  cases ran with
  | ordinary ran => exact current.advance world access funds ran
  | foreign call =>
    cases call with
    | dispatch site prepared found native reply =>
      obtain ⟨args,here,saved⟩ := current
      obtain ⟨_,cap,back⟩ := here.called site found prepared
      have output := hosted.1.1 _ _ _ found native _ _ _ _ _ reply cap.typed
      have kept := hosted.2 _ _ _ _ _ _ reply
      have use := cap.entered .capacity
      have spent := hosted.1.2 _ _ _ found native _ _ _ _ _ reply cap.typed (by unfold assets at funds; omega)
      exact ⟨⟨_,back _ _ (.inr (by simp [native])) output,saved⟩,world.keep kept,Balance.lift (cap.resume output spent) kept⟩

/-- A finite run checks the unresolved preconditions on each actual
    state. It has no condition on any returned frame or pending value. -/
inductive Run (tags : Tags) (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Frame → List Continuation → Memory → σ → Stop → Memory → σ → Prop where
  | stop (access : Requires tags f m) (last : Provider.Step p policy oracle f ks m host (.stop out n) final) :
      Run tags p policy oracle f ks m host out n final
  | next (access : Requires tags f m) (first : Provider.Step p policy oracle f ks m host (.next g stack mid) state)
      (rest : Run tags p policy oracle g stack mid state out n final) :
      Run tags p policy oracle f ks m host out n final

theorem Run.execution (ran : Run tags p policy oracle f ks m host out n final) :
    Provider.Execution p policy oracle f ks m host out n final := by
  induction ran with
  | stop _ last => exact .stop last
  | next _ step _ ih => exact .next step ih

theorem Run.sound (ran : Run tags p policy oracle f ks m host out n final)
    (initial : Current c q inputs f ks) (world : Valid p.records tags m) (supplied : Accounted p oracle)
    (funds : assets f ks .capacity + pending .capacity m ≤ m.held) :
    Ready c q inputs (.stop out n) ∧ Valid p.records tags n ∧
      Balance (assets f ks) m (remaining (.stop out n)) n := by
  induction ran with
  | stop valid last => exact initial.step world valid (by omega) supplied last
  | next valid first _ ih =>
    obtain ⟨next,middle,balance⟩ := initial.step world valid (by omega) supplied first
    obtain ⟨last,kept,remaining⟩ := ih next middle (balance.funded funds)
    exact ⟨last,kept,balance.trans remaining⟩

def replay (tags : Tags) (p : Checked) (policy : RunPolicy) (fuel : Nat) (f : Frame)
    (ks : List Continuation) (m : Memory) :
    Result {x : Stop × Memory // Machine.exec p policy fuel f ks m = .ok x ∧
      Run tags p policy Provider.closed f ks m () x.1 x.2 ()} := do
  match fuel with
  | 0 => throw "execution exhausted its instruction fuel"
  | fuel + 1 =>
    let here ← checkFrame tags f m
    match step : Machine.advance p policy f ks m with
    | .error e => throw e
    | .ok (.stop stop mem) =>
      return ⟨(stop,mem),by simp [Machine.exec,step,bind,Except.bind,pure,Except.pure],.stop here.down (.ordinary step)⟩
    | .ok (.next next rest mem) =>
      let result ← replay tags p policy fuel next rest mem
      return ⟨result.val,by simpa [Machine.exec,step,bind,Except.bind] using result.property.1,
        .next here.down (.ordinary step) result.property.2⟩

theorem Certificate.execute (c : Certificate src p entry) (inputs : Inputs p.records c.root.decl args)
    (world : Valid p.records tags m) (funds : Asset.capacity.frame args + pending .capacity m ≤ m.held)
    (hosted : Accounted p oracle)
    (run : Run tags p policy oracle (frame c.root args) [] m host out n final) :
    Ready c c.root args (.stop out n) ∧ Valid p.records tags n ∧
      Balance (fun a => a.frame args) m (remaining (.stop out n)) n := by
  have start : assets (frame c.root args) [] = (fun a => a.frame args) := funext fun a => a.entry c.root args
  rw [← start]
  exact run.sound (c.start inputs) world hosted (by rw [start]; exact funds)

end Vive.Core.Reference.Ownership.Arena
