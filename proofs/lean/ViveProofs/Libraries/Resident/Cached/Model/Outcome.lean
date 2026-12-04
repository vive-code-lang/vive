-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Strategy
import ViveProofs.Libraries.Resident.Cached.Model.Replies
import ViveProofs.Libraries.Resident.Cached.Installing.Code

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

structure Hooks where
  strategy : Planner.Kind
  projection : StructuralKeys.Plan
  method_ : KeySpec
  settle : SettleSpec
  sound : Sound method_ projection

def allocate (m : Memory) (n : Nat) := { m with attempts := m.attempts+1, held := m.held+n }

def Retired (settlement : Bool) (hooks : Hooks) (cap : Nat) (xs : Storage) (m : Memory) (ok : Bool) (after : Memory) :=
  if settlement then ∃ rs, ok = rs.all id ∧ Replies cap hooks.settle xs m rs after
  else ok = true ∧ after = release (.buffer cap xs) m

structure Scanned (w : Window) (h : Hooks) (pol : RunPolicy) (m : Memory) (done : Bool) (keys : Storage) (next : Memory) :
    Prop where
  large : 1 < w.n
  grant : Stable.Scratch.permits pol m w.n
  read : Reads w h.method_ #[] (allocate m w.n) done keys next

theorem Scanned.valid (g : Scanned w h pol m done keys t) : Ready h.projection keys :=
  g.read.ready h.sound .empty

def Scanned.rows (g : Scanned w h pol m done keys t) : KeySort.Rows :=
  ⟨h.projection,w.n,keys,Nat.lt_of_le_of_lt g.read.size.2.1 w.sized,fun _ low => g.valid.suitable low⟩

theorem Scanned.width (g : Scanned w h pol m true keys t) : g.rows.n = w.n := g.read.size.2.2.mp rfl

/-- Each ordinary exit carries an exact history. Ordering uses the
    keys actually produced, including stateful projection results.
    The child first moves after successful calculation and settlement. -/
inductive Outcome (w : Window) (h : Hooks) (settlement : Bool) (pol : RunPolicy) (m : Memory) :
    Bool → Storage → Memory → Prop where
  | short (size : w.n ≤ 1) : Outcome w h settlement pol m true w.initial m
  | unavailable (many : 1 < w.n) (deny : ¬Stable.Scratch.permits pol m w.n) :
      Outcome w h settlement pol m false w.initial (Stable.Scratch.deny m)
  | projection (input : Scanned w h pol m false keys t) (clean : Retired settlement h w.n keys t ok next_) :
      Outcome w h settlement pol m false w.initial next_
  | planning (input : Scanned w h pol m true keys t) (plan : Planner.Computed h.strategy input.rows pol t none u)
      (clean : Retired settlement h w.n keys u ok next_) : Outcome w h settlement pol m false w.initial next_
  | declined (input : Scanned w h pol m true keys t) (plan : Planner.Computed h.strategy input.rows pol t (some p) u)
      (clean : Retired settlement h w.n keys u false next_) : Outcome w h settlement pol m false w.initial (p.retire next_)
  | sorted (input : Scanned w h pol m true keys t) (plan : Planner.Computed h.strategy input.rows pol t (some p) u)
      (clean : Retired settlement h w.n keys u true next_) (order : Installing.placed w ys p) :
      Outcome w h settlement pol m true ys (p.retire next_)

theorem Outcome.untouched (h : Outcome w hooks mode pol m false ys t) : ys = w.initial := by
  cases h <;> rfl

theorem Outcome.values (h : Outcome w hooks mode pol m ok ys t) (init : w.Valid w.initial) :
    w.Valid ys ∧ Moves w.n (w.read w.initial) (w.read ys) := by
  cases h with
  | sorted _ _ _ moved => exact ⟨moved.valid,moved.moves⟩
  | short | unavailable | projection | planning | declined => exact ⟨init,.same⟩

theorem Outcome.projected (h : Outcome w hooks mode pol m true ys t) (many : 1 < w.n) :
    ∃ keys next, ∃ scan : Scanned w hooks pol m true keys next, ∃ origin,
      Stable.Run scan.rows.positions origin 0 w.n ∧ Installing.Relocated w ys origin := by
  cases h with
  | short bound => omega
  | sorted scan plan _ moved =>
    have order := (plan.sorted _ rfl).sorted
    rw [scan.width] at order
    exact ⟨_,_,scan,_,order,moved⟩

end ViveProofs.Libraries.Resident.Cached
