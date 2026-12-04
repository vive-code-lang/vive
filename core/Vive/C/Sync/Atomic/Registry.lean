-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Lifetime
import Vive.Core.Reference.Library.Cancellation.Registry

/-! The raw C table projects to the language’s registry of live atomic cells. A C count of one denotes the original handle. Larger counts add clones. A zero count is retired. The reference specification is independent of the C code and uses natural counts throughout. -/
namespace Vive.C.Sync.Atomic

open Core.Reference.Library
open Cancellation (Token Registry)

def token (v : Cell) := Token.mk (v.refs.toNat-1) v.value
def registry (h : Heap) : Registry := fun key => (h key).map token

@[simp] theorem registry_put : registry (put h k v) = Cancellation.put (registry h) k (v.map token) := by
  funext key
  unfold registry put Cancellation.put
  split <;> rfl

theorem registry_count (l : Live h) (i : Key) : Cancellation.count (registry h) i = ((h i).map (·.refs.toNat)).getD 0 := by
  cases eq : h i with
  | none => simp [Cancellation.count,registry,eq]
  | some c =>
    have p : c.refs.toNat ≠ 0 := fun z => l.positive i c eq (UInt64.toNat_inj.mp z)
    simp [Cancellation.count,registry,token,eq]; omega

abbrev Observation := Registry × Reply

def spec (h : Registry) : Request → Option Observation
  | .create _ none => some (h,⟨false,none⟩)
  | .create val (some k) => some (Cancellation.put h k (some ⟨0,val⟩),⟨true,some k⟩)
  | .clone k => do
    let v ← h k
    return (Cancellation.put h k (some (Cancellation.retain v)),⟨true,none⟩)
  | .release k => do
    let v ← h k
    return (Cancellation.put h k (Cancellation.release v),⟨true,none⟩)
  | .load k => do
    let v ← h k
    return (h,⟨true,some v.bits⟩)
  | .store k x => do
    let v ← h k
    return (Cancellation.put h k (some {v with bits := x}),⟨true,none⟩)
  | .modify k f x => do
    let v ← h k
    return (Cancellation.put h k (some {v with bits := f.apply v.bits x}),⟨true,some v.bits⟩)
  | .compare k x y => do
    let v ← h k
    let next := if v.bits = x then Cancellation.put h k (some {v with bits := y}) else h
    return (next,⟨true,some v.bits⟩)

def Outcome.logical (r : Outcome) : Observation := (registry r.heap,r.reply)

private theorem plus (c : Cell) (nonzero : c.refs ≠ 0) (room : c.refs.toNat+1 < 2^64) :
    token {c with refs := c.refs+1} = Cancellation.retain (token c) := by
  have ne : c.refs.toNat ≠ 0 := fun e => nonzero (UInt64.toNat_inj.mp e)
  change Token.mk ((c.refs+1).toNat-1) c.value = Token.mk (c.refs.toNat-1+1) c.value
  rw [inc room,Nat.add_sub_cancel,Nat.sub_add_cancel (show 1 ≤ c.refs.toNat by omega)]

private theorem minus (c : Cell) (nonzero : c.refs ≠ 0) :
    (if c.refs == 1 then none else some {c with refs := c.refs - 1}).map token = Cancellation.release (token c) := by
  by_cases one : c.refs = 1
  · simp [one,Cancellation.release,token]
  have enough : 2 ≤ c.refs.toNat := by
    have nz : c.refs.toNat ≠ 0 := fun e => nonzero (UInt64.toNat_inj.mp e)
    have no : c.refs.toNat ≠ 1 := fun e => one (UInt64.toNat_inj.mp e)
    omega
  obtain ⟨j,eq⟩ : ∃ j, c.refs.toNat-1=j+1 := ⟨c.refs.toNat-2,by omega⟩
  simp only [beq_eq_false_iff_ne.mpr one,Bool.false_eq_true,↓reduceIte,Option.map_some,token,
    Cancellation.release,dec nonzero,eq,Nat.add_sub_cancel]
  change some (Token.mk ((c.refs-1).toNat-1) c.value) = _
  rw [dec nonzero,eq,Nat.add_sub_cancel]

theorem Checked.refines (s : Checked text) (live : Live h) (ok : Ready h q) :
    (Atomic.run text h q).map Outcome.logical = spec (registry h) q := by
  rw [s.run]
  cases ok with
  | declined => rfl
  | create _ _ => simp [spec,Code.eval,Request.op,Op.expected,created,Outcome.logical,registry_put,token]
  | @clone k c hit room =>
    have eq := plus c (live.positive _ _ hit) room
    simp [spec,registry,hit,Code.eval,Request.op,Op.expected,increased,Outcome.logical,eq]
  | @release k c hit =>
    have eq := minus c (live.positive _ _ hit)
    simp only [spec,registry,hit,Code.eval,Request.op,Op.expected]
    change some (Outcome.logical (decreased h k c 1 1 .acqRel)) = some (Cancellation.put (registry h) k (Cancellation.release (token c)),⟨true,none⟩)
    simp only [decreased,Outcome.logical,registry_put,eq]
  | load hit | store hit | modify hit =>
    simp [spec,registry,hit,Code.eval,Request.op,Op.expected,post,Access.writes?,Outcome.logical,token]
  | @compare k c x y hit =>
    by_cases yes : c.value = x <;>
      simp [spec,registry,hit,Code.eval,Request.op,Op.expected,Atomic.compare,yes,post,Access.writes?,Outcome.logical,token]

end Vive.C.Sync.Atomic
