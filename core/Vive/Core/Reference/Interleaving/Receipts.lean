-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.HostState
import Vive.Core.Reference.Interleaving.Bank
import Vive.Core.Reference.FrameOccupancy.Inventory
import Vive.Core.Reference.Provider.Ownership
import Vive.Core.Reference.Provider.Transport

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open FrameOccupancy

/-- A native invocation on an actual worker, after successful preflight. -/
structure Request (p : Checked) (a : Activation) where
  name : String
  types : List Ty
  xs : List Nat
  ws : List CallWindow
  yes : Nat
  no : Nat
  site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name types xs ws) yes no)
  callee : CheckedProc
  found : Machine.findProc p name = .ok callee
  leaf : NativeLeaf
  native : callee.decl.nativeLeaf = some leaf
  actual : Slots
  parents : List (Nat × ByteView)
  prepared : prepareCall a.frame.slots xs ws = .ok (some (actual,parents))
  typed : Composition.Inputs p.records callee.decl actual
  abi : Provider.direct callee.decl = true
  checked : Foreign.checkShape callee.decl p.records = .ok ()
  routed : Routed callee.decl xs ws
  bounds : ∀ i ∈ xs, i < a.frame.slots.size

def Request.resume {a : Activation} (r : Request p a) (out : Effect) :=
  {a with frame := Provider.resume a.frame r.xs r.parents r.yes r.no out}

/-- The obligation applies only to typed arguments, and to declarations
    that the worker graph actually names. No liveness is presumed. -/
def Respondent (p : Checked) (names : List String) (driver : Driver σ) : Prop :=
  ∀ name ∈ names, ∀ q, p.findProc? name = some q → q.decl.nativeLeaf.isSome = true →
    ∀ args m host out next, driver q.decl args m host = .ok (some out,next) →
      FrameOccupancy.Composition.Inputs p.records q.decl args →
        Provider.Contract (Provider.stored p.records) q.decl args m out

structure Receipt (driver : Driver σ) (r : Request p a) (m : Memory) (before : σ)
    (out : Effect) (after : σ) : Prop where
  reply : driver r.callee.decl r.actual m before = .ok (some out,after)
  contract : Provider.Contract (Provider.stored p.records) r.callee.decl r.actual m out

theorem Receipt.supplied {r : Request p a} (receipt : Receipt driver r m host out next) :
    Supply p r.callee.decl r.actual out.ok out.slots := by
  obtain ⟨_,_,issued⟩ := receipt.contract.frame
  exact ⟨receipt.contract.supply r.abi,_,issued⟩

theorem Receipt.confined {r : Request p a} (handled : Receipt driver r m before out after) :
    Confined (Provider.actualWrites r.callee.decl r.xs a.frame.slots) m out.mem :=
  Provider.confined_window r.routed.2.1 r.prepared handled.contract.edits.confined

theorem Receipt.exchange {j : Nat} {r : Request p a} (handled : Receipt driver r m before out after)
    (formal : r.callee.decl.args[j]? = some slot) (ty : slot.ty = .buf elem) :
    let i := r.xs[j]!
    r.actual[j]! = a.frame.slots[i]! ∧ (moveArgs a.frame.slots r.xs)[i]! = none ∧
      (∀ k, r.xs[k]? = some i → k = j) ∧
      Provider.Exchange (Provider.stored p.records) elem a.frame.slots[i]! out.ok (r.resume out).frame.slots[i]! := by
  obtain ⟨inside,atIndex⟩ := List.getElem?_eq_some_iff.mp formal
  have routed := r.routed.2.2 ⟨j,inside⟩ (by simp [atIndex,ty])
  have present : r.actual[j]!.isSome = slot.live := by
    simpa only [CallInventory.value_eq_join] using r.typed.present j slot formal
  have pos : j < r.xs.length := by rwa [r.routed.1]
  have actual : r.xs[j]? = some r.xs[j]! := by simp [pos]
  exact handled.contract.transport r.checked formal ty present r.prepared actual routed.1
    (r.bounds _ (List.mem_of_getElem? actual)) routed.2

/-- Evidence for the instruction selected inside an ordinary scheduler
    step. Allocation refusal leaves slot contents and memory intact. -/
inductive Action (p : Checked) (policy : RunPolicy) (m : Memory) : Task → Task → Memory → Prop
  | same : Action p policy m t t m
  | denied (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
      (eligible : Provider.canRefuse op = true) :
      Action p policy m (.active a) (.active {a with frame := {a.frame with pc := n}}) m
  | scheduled (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
      (effect : Provider.Observed a.frame.proc.decl op a.frame.slots ok slots)
      (update : Update op a.frame.slots m slots after)
      (permitted : ∀ bank, op = .bank bank → Scoped bank a.frame.slots ok) :
      Action p policy m (.active a)
        (.active {a with frame := {a.frame with pc := if ok then y else n,slots},held,banks}) after
  | advance (ran : Machine.advance p policy a.frame a.stack m = .ok (.next b.frame b.stack n)) :
      Action p policy m (.active a) (.active b) n
  | stop (ran : Machine.advance p policy a.frame a.stack m = .ok (.stop (.returned ok slots) n)) :
      Action p policy m (.active a) (.returned (.returned ok slots) held banks) n
  | launch (site : Parallel.site a.frame.proc a.frame.pc = .ok fork)
      (left : Machine.findProc p fork.left.name = .ok lp) (right : Machine.findProc p fork.right.name = .ok rp) :
      Action p policy m (.active a) (.joining (suspend a fork) fork cut
        (.active {frame := Machine.frame lp (gather a.frame.slots fork.left),held := lh,banks := lb})
        (.active {frame := Machine.frame rp (gather a.frame.slots fork.right),held := rh,banks := rb})) m
  | joined : Action p policy m (.joining a fork cut (.returned (.returned l xs) lh lb) (.returned (.returned r ys) rh rb))
      (.active {a with frame := ⟨a.frame.proc,fork.continuation l r,
        restoreArgs (restoreArgs a.frame.slots fork.left.slots xs) fork.right.slots ys⟩,held,banks}) m

/-- Observations are nested at the selected worker's actual position.
    Waiting leaves every frame and the shared Reference world intact. -/
inductive Event (driver : Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) :
    Task → World → σ → Task → World → σ → Prop
  | ordinary (step : Scheduler.step p cfg {policy with admitParallel := admit} tick w t = .ok (next,v))
      (action : Action p policy w.memory t next v.memory) :
      Event driver p cfg policy t w host next v host
  | wait (r : Request p a) (waiting : driver r.callee.decl r.actual w.memory host = .ok (none,after)) :
      Event driver p cfg policy (.active a) w host (.active a) w after
  | call {r : Request p a} (event : Receipt driver r w.memory host out after) :
      Event driver p cfg policy (.active a) w host (.active (r.resume out)) {w with memory := out.mem} after
  | left (change : Event driver p cfg policy l w host next v after) :
      Event driver p cfg policy (.joining a f cut l r) w host (.joining a f cut next r) v after
  | right (change : Event driver p cfg policy r w host next v after) :
      Event driver p cfg policy (.joining a f cut l r) w host (.joining a f cut l next) v after

inductive Trace (driver : Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) :
    Task → World → σ → Task → World → σ → Prop
  | empty : Trace driver p cfg policy t w host t w host
  | step (e : Event driver p cfg policy before w host t v next)
      (rest : Trace driver p cfg policy t v next last final state) :
      Trace driver p cfg policy before w host last final state

structure Preserves (driver : Driver σ) (p : Checked) (I : σ → Prop) : Prop where
  wait : ∀ a (r : Request p a) m host after, I host → driver r.callee.decl r.actual m host = .ok (none,after) → I after
  call : ∀ a (r : Request p a) m host out after, I host → Receipt driver r m host out after → I after

theorem Event.reachable (e : Event driver p cfg policy t w host u v next)
    (law : Preserves driver p I) (start : I host) : I next := by
  induction e with
  | ordinary => exact start
  | wait r h => exact law.wait _ r _ _ _ start h
  | call h => exact law.call _ _ _ _ _ _ start h
  | left _ ih | right _ ih => exact ih start

theorem Trace.reachable (trace : Trace driver p cfg policy t w host u v next)
    (law : Preserves driver p I) (start : I host) : I next := by
  induction trace with
  | empty => exact start
  | step first _ ih => exact ih (first.reachable law start)

/-- At a transfer the external bank must debit what the worker
    receives and credit what it gives up. Waiting has no custody effect. -/
structure Accounted (driver : Driver σ) (p : Checked) (bond : σ → Ownership.Asset → Nat) : Prop where
  wait : ∀ a (r : Request p a) m host after, driver r.callee.decl r.actual m host = .ok (none,after) →
    bond host = bond after
  call : ∀ a (r : Request p a) m host out after, Receipt driver r m host out after →
    ∀ asset, bond host asset + asset.frame r.actual = bond after asset + asset.frame out.slots

end Vive.Core.Reference.Interleaving.Hosted
