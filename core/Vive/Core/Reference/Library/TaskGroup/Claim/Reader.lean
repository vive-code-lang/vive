-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.TaskGroup.Claim.Point

/-! Follow the selected claim routine with symbolic queue, view
    and job values. The checked paths distinguish an empty queue,
    a refused reservation, and a reservation followed by a take. -/
namespace Vive.Core.Reference.Library.TaskGroup.Claim

open Adapter
inductive Scalar where | count | index deriving DecidableEq
inductive Object where | jobs | arena | rest | item deriving DecidableEq
abbrev Sample (more ok : Bool) := {r : Request // r.more = more ∧ r.ok = ok}

def env {more ok : Bool} (x : Sample more ok) : Env Scalar Object where
  policy := x.val.policy
  scalar := fun | .count => x.val.count | .index => x.val.index
  object := fun | .jobs => x.val.original | .arena => view x.val.pool | .rest => x.val.rest | .item => x.val.item
  memory := fun | 0 => x.val.memory | _ => x.val.final

abbrev State := Template Scalar Object
variable {more ok : Bool}

private theorem positive (x : Sample more ok) : IR.Cmp.lt.eval 0 x.val.count = more := by
  have eq := x.property.1
  simp only [IR.Cmp.eval,Request.count,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' x.val.fits]
  exact eq

private def compare : (f : IR.Cmp) → (a b : Number Scalar) → Option (Comparison (@env more ok) f a b)
  | .lt, .lit v, .ref .count => if h : v = 0 then some ⟨more,by cases h; exact positive⟩ else none
  | _, _, _ => none

private def calculate : (f : IR.Bin) → (a b : Number Scalar) → Option (Calculation (@env more ok) f a b)
  | .sub, .ref .count, .lit v => if h : v = 1 then some ⟨.ref .index,by cases h; intro; rfl⟩ else none
  | _, _, _ => none

theorem reserve (r : Request) (more_ : r.more) (got : liveAt slots p = .ok (view r.pool))
    (pos : readArg slots idx = .ok r.index) :
    runOp r.policy slots r.memory (.destination (.claim dst p idx)) =
      .ok ⟨r.ok,if r.ok then slots.set! dst (word r.index) else slots,r.final⟩ := by
  have arena_ : Reference.arena slots p = .ok r.pool := by simp [Reference.arena,got,view,bind,Except.bind,pure,Except.pure]
  cases issued : Destination.claim? r.memory.arenas[r.pool]! r.index.toNat <;>
    simp [runOp,destinationOp,arena_,pos,Request.final,Request.store,Request.ok,more_,Request.reserved,Request.arena,
      issued,word,bind,Except.bind,pure,Except.pure]

private def primitive (op : Op) (s : State) (m : Nat) : Option (Adapter.Effect (@env more ok) op s m) :=
  match op with
  | .len d i =>
    if h : s.object? i = some .jobs then
      some ⟨true,s.set! d (.word (.ref .count)),m,fun x => by
        have r : liveAt ((env x).slots s) i = .ok (.buffer x.val.capacity x.val.jobs) := (env x).held h
        simp only [runOp,readLength,r,Env.put,bind,Except.bind,pure,Except.pure]
        rfl⟩
    else none
  | .take i j =>
    if h : more ∧ s.object? i = some .jobs then
      some ⟨true,(s.set! i (.object .rest)).set! j (.object .item),m,fun x => by
        have r : liveAt ((env x).slots s) i = .ok (.buffer x.val.capacity x.val.jobs) := (env x).held h.2
        have last := x.val.selected_last (x.property.1.trans h.1)
        simp only [take_buffer r,last,Env.put]
        rfl⟩
    else none
  | .destination (.claim dst pool i) =>
    if h : m = 0 ∧ more ∧ s.object? pool = some .arena ∧ s.number? i = some (.ref .index) then
      some ⟨ok,if ok then s.set! dst (.word (.ref .index)) else s,if ok then 1 else 0,fun x => by
        have pos : readArg ((env x).slots s) i = .ok x.val.index := (env x).arg h.2.2.2
        have src : liveAt ((env x).slots s) pool = .ok (view x.val.pool) := (env x).held h.2.2.1
        have one := reserve (dst := dst) x.val (x.property.1.trans h.2.1) src pos
        rw [h.1]
        dsimp only
        change runOp x.val.policy ((env x).slots s) x.val.memory _ = _
        rw [one,x.property.2]
        cases ok
        · simp [Request.final,x.property.2,env]
        · simp only [if_true,Env.put]; rfl⟩
    else none
  | _ => none

def reader (more ok : Bool) (p : Checked) : Reader (@env more ok) p where
  compare := compare
  calculate := calculate
  primitive := primitive

end Vive.Core.Reference.Library.TaskGroup.Claim
