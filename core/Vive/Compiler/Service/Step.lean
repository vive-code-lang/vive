-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Query
import Vive.Compiler.Correspondence.Scheduling.Routing

/-! Resolve the query of the worker reached through the scheduler’s
nested fork selector at the specified tick. -/
namespace Vive.Compiler.Service.Launch
open Vive.Core Reference
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Correspondence
open Scheduling (Branch)

def selected (m : Memory) (i : Nat) : Task → Query
  | .active a => question a m
  | .returned .. => .fixed
  | .joining _ _ _ l r =>
    match Scheduling.turn i l r with
    | .child .left => selected m (i/2) l
    | .child .right => selected m (i/2) r
    | _ => .fixed

/-- A tick's configuration query determines the entire scheduler step,
including a diagnostic or a wait. -/
theorem step_same {w : World} (eq : restrict (selected w.memory i t) c = restrict (selected w.memory i t) d) :
    Scheduler.step p c (policy c admitted) i w t = Scheduler.step p d (policy d admitted) i w t := by
  induction t generalizing i with
  | active => exact active eq
  | returned => rfl
  | joining a site cut l r il ir =>
    cases h : Scheduling.turn i l r with
    | child side =>
      cases side <;> simp only [selected,h] at eq
      · let b : Branch := ⟨a,site,cut,.left,r⟩
        exact (Branch.visit (b := b) h).trans ((congrArg (Except.map b.nest) (il eq)).trans (Branch.visit (b := b) h).symm)
      · let b : Branch := ⟨a,site,cut,.right,l⟩
        exact (Branch.visit (b := b) h).trans ((congrArg (Except.map b.nest) (ir eq)).trans (Branch.visit (b := b) h).symm)
    | collect | propagate =>
      induction l using Scheduling.forms <;> induction r using Scheduling.forms <;>
        first | rfl | contradiction

def Query.tests : Query → List Test
  | .fixed | .publication => []
  | .branch => [.flag .branch]
  | .allocator => [.flag .allocation]
  | .bank key => [.flag .allocation,.deny key]
  | .channel => [.flag .channelIO]
  | .transaction => [.flag .cancel,.flag .deliver,.flag .ack]

theorem Query.answer {s : Domain} {q : Query} (ok : Ready s q.tests) (seen : s.has cfg) :
    restrict q cfg = restrict q s.value := by
  have bit (f) (ask : Test.flag f ∈ q.tests) : f.read cfg = f.read s.value := ok _ ask cfg seen
  cases q
  case fixed | publication => rfl
  · have h : cfg.branch = s.value.branch := bit .branch (.head _)
    simp only [restrict,h]
  · have h : cfg.allocation = s.value.allocation := bit .allocation (.head _)
    simp only [restrict,h]
  · rename_i key
    have h : cfg.allocation = s.value.allocation := bit .allocation (.head _)
    have same : (cfg.deny == some key) = (s.value.deny == some key) := ok (.deny key) (.tail _ (.head _)) cfg seen
    have deny : (cfg.deny = some key) ↔ (s.value.deny = some key) := by simpa using Bool.eq_iff_iff.mp same
    simp only [restrict,h,deny]
  · have h : cfg.channelIO = s.value.channelIO := bit .channelIO (.head _)
    simp only [restrict,h]
  · have a : cfg.cancel = s.value.cancel := bit .cancel (.head _)
    have b : cfg.deliver = s.value.deliver := bit .deliver (.tail _ (.head _))
    have c : cfg.ack = s.value.ack := bit .ack (.tail _ (.tail _ (.head _)))
    simp only [restrict,a,b,c]

end Vive.Compiler.Service.Launch
