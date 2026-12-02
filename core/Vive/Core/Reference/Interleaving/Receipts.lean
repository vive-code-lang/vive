-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.HostState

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
  checked : Foreign.checkShape callee.decl p.records = .ok ()
  routed : Routed callee.decl xs ws
  bounds : ∀ i ∈ xs, i < a.frame.slots.size

def Request.resume {a : Activation} (r : Request p a) (out : Effect) :=
  {a with frame := Provider.resume a.frame r.xs r.parents r.yes r.no out}

structure Receipt (driver : Driver σ) (r : Request p a) (m : Memory) (before : σ)
    (out : Effect) (after : σ) : Prop where
  reply : driver r.callee.decl r.actual m before = .ok (some out,after)
  contract : Provider.Contract (Provider.stored p.records) r.callee.decl r.actual m out

theorem Receipt.confined {r : Request p a} (handled : Receipt driver r m before out after) :
    Confined (Provider.actualWrites r.callee.decl r.xs a.frame.slots) m out.mem :=
  Provider.confined_window r.prepared handled.contract.edits.confined

theorem Receipt.exchange {j : Nat} {r : Request p a} (handled : Receipt driver r m before out after)
    (formal : r.callee.decl.args[j]? = some slot) (ty : slot.ty = .buf elem) :
    let i := r.xs[j]!
    r.actual[j]! = a.frame.slots[i]! ∧ (moveArgs a.frame.slots r.xs)[i]! = none ∧
      (∀ k, r.xs[k]? = some i → k = j) ∧
      Provider.Exchange (Provider.stored p.records) elem a.frame.slots[i]! out.ok (r.resume out).frame.slots[i]! := by
  obtain ⟨inside,atIndex⟩ := List.getElem?_eq_some_iff.mp formal
  have routed := r.routed.2 ⟨j,inside⟩ (by simp [atIndex,ty])
  have present : r.actual[j]!.isSome = slot.live := by
    simpa only [CallInventory.value_eq_join] using r.typed.present j slot formal
  have pos : j < r.xs.length := by rwa [r.routed.1]
  have actual : r.xs[j]? = some r.xs[j]! := by simp [pos]
  exact handled.contract.transport r.checked formal ty present r.prepared actual routed.1
    (r.bounds _ (List.mem_of_getElem? actual)) routed.2

/-- Observations are nested at the selected worker's actual position.
    Waiting leaves every frame and the shared Reference world intact. -/
inductive Event (driver : Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) :
    Task → World → σ → Task → World → σ → Prop
  | ordinary (step : Scheduler.step p cfg policy tick w t = .ok (next,v)) :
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

end Vive.Core.Reference.Interleaving.Hosted
