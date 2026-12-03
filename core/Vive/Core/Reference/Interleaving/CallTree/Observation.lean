-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Pending

/-! Witness the observations made by one scheduled turn. Ordinary
    call preflight, stack management, fork and join are structural.
    An operation and a provider answer record their actual inputs. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

def Observe.frame (o : Observe α) (policy : RunPolicy) (f : Frame) (m : Memory) :=
  match f.proc.code[f.pc]? with
  | some (.step op ..) => (runOp policy f.slots m op).toOption.elim [] (o.operation op f.slots m)
  | _ => []

inductive Edge (o : Observe α) (d : Hosted.Driver σ) (p : Checked) (policy : RunPolicy) :
    Task → Memory → σ → List α → Task → Memory → σ → Prop where
  | same : Edge o d p policy t m h [] t m h
  | local_ {a b : Activation} (run : Machine.advance p policy a.frame a.stack m = .ok (.next b.frame b.stack n)) :
    Edge o d p policy (.active a) m h (o.frame policy a.frame m) (.active b) n h
  | execute {a b : Activation} (site : a.frame.proc.code[a.frame.pc]! = .step op y no)
      (act : Change policy a.frame.proc.decl a.frame.slots m op out)
      (at_ : b.frame = next a.frame y no out.ok out.slots) (stack : b.stack = a.stack) :
    Edge o d p policy (.active a) m h (o.operation op a.frame.slots m out) (.active b) out.mem h
  | stop {a : Activation} (run : Machine.advance p policy a.frame a.stack m = .ok (.stop stop n)) :
    Edge o d p policy (.active a) m h [] (.returned stop held banks) n h
  | waiting {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args ws) y no))
      (prepared : prepareCall a.frame.slots args ws = .ok (some (actual,parents)))
      (found : Machine.findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
      (reply : d callee.decl actual m h = .ok (none,k)) :
    Edge o d p policy (.active a) m h [] (.active a) m k
  | answer {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args ws) y no))
      (prepared : prepareCall a.frame.slots args ws = .ok (some (actual,parents)))
      (found : Machine.findProc p name = .ok callee) (native : callee.decl.nativeLeaf = some leaf)
      (reply : d callee.decl actual m h = .ok (some out,k)) :
    Edge o d p policy (.active a) m h (o.answer callee.decl actual m out)
      (.active {a with frame := Provider.resume a.frame args parents y no out}) out.mem k
  | fork {a : Activation} (site : Parallel.site a.frame.proc a.frame.pc = .ok fork)
      (lp : Machine.findProc p fork.left.name = .ok left) (rp : Machine.findProc p fork.right.name = .ok right) :
    Edge o d p policy (.active a) m h []
      (.joining (suspend a fork) fork cut
        (.active {frame := Machine.frame left (gather a.frame.slots fork.left),held := lh,banks := lb})
        (.active {frame := Machine.frame right (gather a.frame.slots fork.right),held := rh,banks := rb})) m h
  | joined {a : Activation} :
    Edge o d p policy (.joining a fork cut (.returned (.returned l xs) lh lb) (.returned (.returned r ys) rh rb)) m h []
      (.active {a with frame := merge a.frame fork l xs r ys,held,banks}) m h
  | faultLeft : Edge o d p policy (.joining a fork cut (.returned (.fault why) held banks) r) m h []
      (.returned (.fault why) held banks) m h
  | faultRight : Edge o d p policy (.joining a fork cut l (.returned (.fault why) held banks)) m h []
      (.returned (.fault why) held banks) m h
  | left (step : Edge o d p policy t m h xs u n k) :
    Edge o d p policy (.joining a f cut t r) m h xs (.joining a f cut u r) n k
  | right (step : Edge o d p policy t m h xs u n k) :
    Edge o d p policy (.joining a f cut l t) m h xs (.joining a f cut l u) n k

theorem observe (event : Hosted.Event d p cfg policy t w h u v k) (o : Observe α) :
    ∃ xs, Edge o d p policy t w.memory h xs u v.memory k := by
  induction event with
  | wait r response => exact ⟨_,.waiting r.site r.prepared r.found r.native response⟩
  | call response =>
    rename_i r
    exact ⟨_,.answer r.site r.prepared r.found r.native response.reply⟩
  | left _ ih => obtain ⟨_,step⟩ := ih; exact ⟨_,.left step⟩
  | right _ ih => obtain ⟨_,step⟩ := ih; exact ⟨_,.right step⟩
  | ordinary _ act =>
    have map {t u m n h} (act : Hosted.Action p policy m t u n) : ∃ xs, Edge o d p policy t m h xs u n h := by
      cases act with
      | same => exact ⟨_,.same⟩
      | denied at_ can => exact ⟨_,.execute (hit at_) (.denied can) rfl rfl⟩
      | scheduled at_ op mem _ => exact ⟨_,.execute (hit at_) (.scheduled op mem) rfl rfl⟩
      | advance raw => exact ⟨_,.local_ raw⟩
      | stop raw => exact ⟨_,.stop raw⟩
      | launch site lp rp => exact ⟨_,.fork site lp rp⟩
      | joined => exact ⟨_,.joined⟩
    exact map act

end Vive.Core.Reference.Interleaving.CallTree
