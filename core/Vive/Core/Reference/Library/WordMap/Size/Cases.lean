-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Size.Model
import Vive.Core.Reference.Library.WordMap.Rehash.Loop
import Vive.Core.Reference.Library.Adapter.Structure

/-! Partition public resize requests by their actual branch and result.
    The shrink path also chooses between the existing count and the floor. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Size

open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] {q : Operation}

inductive Phase where
  | skipped | exhausted | resizing (ok : Bool)
  deriving DecidableEq

structure Status where
  phase : Phase
  prefer : Bool
  deriving DecidableEq

def Status.all : List Status :=
  [Phase.skipped,.exhausted,.resizing false,.resizing true].flatMap fun p => [⟨p,false⟩,⟨p,true⟩]

theorem Status.covers (s : Status) : s ∈ Status.all := by
  obtain ⟨p,b⟩ := s
  cases b <;> cases p <;> first | decide | (rename_i t; cases t <;> decide)

def Status.active (s : Status) := s.phase != .skipped
def Status.moves (s : Status) := s.phase matches .resizing _
def Status.ok (s : Status) (q : Operation) := match s.phase with
  | .skipped => q != .reserve
  | .exhausted => false
  | .resizing b => b

def Request.target (r : Request q K) := r.chosen.getD Capacity.largest
def Request.moves (r : Request q K) := r.active && r.chosen.isSome
def Request.units (r : Request q K) := if r.moves then Rehash.work r.table.width r.table.len r.target else 0

def Request.status (r : Request q K) : Status :=
  let phase := if r.active then (if r.chosen.isSome then .resizing r.outcome.ok else .exhausted) else .skipped
  ⟨phase,decide (r.table.len < r.count)⟩

theorem Request.active_status (r : Request q K) : r.status.active = r.active := by
  unfold status Status.active
  cases r.active <;> cases r.chosen.isSome <;> simp

theorem Request.moves_status (r : Request q K) : r.status.moves = r.moves := by
  unfold status Status.moves moves
  cases r.active <;> cases r.chosen.isSome <;> rfl

theorem Request.ok_status (r : Request q K) : r.status.ok q = r.outcome.ok := by
  unfold status Status.ok
  cases a : r.active
  · rw [r.disabled a]; rfl
  cases e : r.chosen
  · rw [r.unavailable a e]; rfl
  · rfl

theorem Request.selected (r : Request q K) (run_ : r.moves) :
    r.chosen = some r.target ∧ Layout r.target ∧ r.table.len ≤ room r.target ∧
      r.outcome = Rehash.resize r.table r.target r.policy r.mem := by
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp run_
  have pick : r.chosen = some r.target := by
    obtain ⟨n,h⟩ := Option.isSome_iff_exists.mp c
    rw [target,h]; rfl
  obtain ⟨lay,le⟩ := r.legal r.target (by rw [planned,if_pos a,pick])
  exact ⟨pick,lay,le,r.active_target a pick⟩

theorem Request.stable (r : Request q K) (e : r.moves = false) :
    r.outcome.table = r.table ∧ r.outcome.mem = r.mem := by
  cases a : r.active
  · rw [r.disabled a]; simp
  cases p : r.chosen
  · rw [r.unavailable a p]; simp
  · simp [moves,a,p] at e

abbrev Sample (q : Operation) (s : Status) (K : Type := UInt64) [KeyForm K] [DecidableEq K] := {r : Request q K // r.status = s}
variable {s : Status}

inductive Mark where
  | arg | count | width | mask | quarter | capacity | need | target | resultMask
  deriving DecidableEq
abbrev Frame := Structured Mark Bool
abbrev Slot := Symbol Mark (Payload Mark Bool)

def arg (q : Operation) : Number Mark := if q = .fit then .lit 0 else .ref .arg
def base (q : Operation) : Number Mark := if q = .reserve then .ref .width else .lit 0
def need (q : Operation) (s : Status) : Number Mark := if q = .reserve then .ref .need
  else if s.prefer then arg q else .ref .count

def values (x : Sample q s K) : Env Mark Bool where
  scalar
    | .arg => x.val.argument
    | .count => x.val.table.len.toUInt64
    | .width => x.val.table.width.toUInt64
    | .mask => mask x.val.table.width
    | .quarter => x.val.table.width.toUInt64 >>> 2
    | .capacity => x.val.table.capacity.toUInt64
    | .need => x.val.need.toUInt64
    | .target => x.val.target.toUInt64
    | .resultMask => mask x.val.outcome.table.width
  object updated := if updated then x.val.outcome.table.storage x.val.read else x.val.table.storage x.val.read
  policy := x.val.policy
  memory m := if m = 0 then x.val.mem else x.val.outcome.mem
  units := x.val.units

abbrev env (x : Sample q s K) := (values x).structured

theorem active (x : Sample q s K) : s.active = x.val.active := by rw [← x.val.active_status,x.property]
theorem moves (x : Sample q s K) : s.moves = x.val.moves := by rw [← x.val.moves_status,x.property]
theorem ok (x : Sample q s K) : s.ok q = x.val.outcome.ok := by rw [← x.val.ok_status,x.property]

theorem counted (x : Sample q s K) : (env x).number (arg q) = x.val.count.toUInt64 := by
  unfold arg Request.count
  split
  · rfl
  · change x.val.argument = x.val.argument.toNat.toUInt64
    simp
theorem based (x : Sample q s K) : (env x).number (base q) = x.val.base.toUInt64 := by
  unfold base Request.base; split <;> rfl
theorem prefer (x : Sample q s K) : decide (x.val.table.len < x.val.count) = s.prefer :=
  congrArg Status.prefer x.property

theorem needed (x : Sample q s K) : (env x).number (need q s) = x.val.need.toUInt64 := by
  by_cases res : q = .reserve
  · rw [need,if_pos res]; rfl
  rw [need,if_neg res,Request.need,if_neg res,←prefer x]
  by_cases lt : x.val.table.len < x.val.count
  · simp only [lt,decide_true,↓reduceIte,Nat.max_eq_right (Nat.le_of_lt lt)]
    exact counted x
  · simp only [lt,decide_false,Bool.false_eq_true,↓reduceIte,Nat.max_eq_left (Nat.le_of_not_gt lt)]
    rfl

end Size

end Vive.Core.Reference.Library.WordMap
