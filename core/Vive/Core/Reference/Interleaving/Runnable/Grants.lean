-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler.Execution

/-! The data and protocol proofs meet at the operations the scheduler
    performs on its grants. These obligations concern the current task,
    including a pair of workers ready to return to a parked caller. -/
namespace Vive.Core.Reference.Interleaving.Runnable
open Scheduler (Task World Activation)

def grants (q : CheckedProc) := Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model

structure ActiveGrants (p : Checked) (cfg : Runtime.Service.RunOptions) (w : World) (a : Activation) : Prop where
  call : ∀ {name ts xs ws y n child actual parents},
    a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n) →
    prepareCall a.frame.slots xs ws = .ok (some (actual,parents)) → Machine.findProc p name = .ok child →
    child.decl.nativeLeaf.isSome = false →
    (Scheduler.partition (Capabilities.callCut a.frame.proc a.frame.pc child.decl) a.held).isOk
  fork : ∀ {site left right}, Parallel.site a.frame.proc a.frame.pc = .ok site →
    Machine.findProc p site.left.name = .ok left → Machine.findProc p site.right.name = .ok right →
    (Scheduler.partition (Capabilities.forkCut a.frame.proc site left.decl right.decl) a.held).isOk
  ret : ∀ {ok}, a.frame.proc.code[a.frame.pc]? = some (.ret ok) → a.stack ≠ [] →
    ∃ k rest, a.saved = k::rest ∧ (Scheduler.rejoin k.cut a.held k.held).isOk
  protocol : ∀ {op y n}, a.frame.proc.code[a.frame.pc]? = some (.step (.protocol op) y n) →
    (∀ b i, op = .sendWord b i → (readArg a.frame.slots (.reg i)).isOk) →
    (Scheduler.runProtocol cfg a w op.model y n).isOk

def Joins (cut : Standard.Cut) : Task → Task → Prop
  | .returned (.returned ..) lh _, .returned (.returned ..) rh _ => (Scheduler.rejoin cut lh rh).isOk
  | _, _ => True

def Supports (active : Activation → Prop) : Task → Prop
  | .returned .. => True
  | .active a => active a
  | .joining _ _ cut l r => Supports active l ∧ Supports active r ∧ Joins cut l r

abbrev Grants (p : Checked) (cfg : Runtime.Service.RunOptions) (t : Task) (w : World) :=
  Supports (ActiveGrants p cfg w) t

theorem result {x : Result α} (ok : x.isOk) : ∃ v, x = .ok v := by
  cases x with
  | ok _ => exact ⟨_,rfl⟩
  | error _ => contradiction

/-- In the actual recursive scheduler, readiness of all active workers
    and of the grants at every completed join suffices for any selection. -/
theorem visit {advance : Activation → σ → Result (Task × σ)}
    (ok : Supports (fun a => (advance a s).isOk) t) :
    (Scheduler.visit advance tick s t).isOk := by
  induction t generalizing tick with
  | active => exact ok
  | returned => rfl
  | joining a site cut left right il ir =>
    obtain ⟨l,r,joins⟩ := ok
    rw [Scheduler.visit.eq_def]
    dsimp only
    split
    · rfl
    · rfl
    · rename_i x xs lh lb y ys rh rb
      obtain ⟨_,joined⟩ := result (x := Scheduler.rejoin cut lh rh) joins
      rw [joined]; rfl
    · obtain ⟨⟨_,_⟩,l⟩ := result (il (tick := tick/2) l)
      obtain ⟨⟨_,_⟩,r⟩ := result (ir (tick := tick/2) r)
      split <;> try split
      all_goals first | rw [l]; rfl | rw [r]; rfl

end Vive.Core.Reference.Interleaving.Runnable
