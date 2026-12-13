-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Contiguous.Model

/-! Describe the symbolic images and physical endpoints used by the
    selected moves. All the represented endpoints fit in a word. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Contiguous
open Image.Blocks

open Adapter
abbrev Input (α : Type) [Resident α] := Sample (fun r : Request α => classify r.deq)
abbrev ring (x : Input α s) := x.val.deq
theorem path (x : Input α s) : Holds (ring x) s := holds x.property
theorem wrappedPath (x : Input α s) (h : s ≠ .keep) : Space (ring x) := by
  apply space x.val.valid
  cases s
  · contradiction
  all_goals exact (path x).1

inductive Mark where | zero | head | cap | len | low | high | free | cut | stop
  deriving DecidableEq
inductive State where | old | shifted | front | back | done
  deriving DecidableEq
abbrev Frame := Structured Mark State
abbrev Slot := Symbol Mark (Payload Mark State)
def key (k : Mark) : Number Mark := if k = .zero then .lit 0 else .ref k
def obj (k : State) : Slot := .object (.atom k)
def pack (s : State) (p : Mark) : Slot := .object (.tuple [.atom s,.word (key p)])
def position : Route → Mark | .keep => .head | .back => .low | .endPack => .free | _ => .zero
def finish (s : Route) := pack (if s = .keep then .old else .done) (position s)

def loc (x : Input α s) : Mark → Nat
  | .zero => 0
  | .head => (ring x).head
  | .cap => (ring x).cap
  | .len => (ring x).len
  | .low => (ring x).low
  | .high => (ring x).high
  | .free => free (ring x)
  | .cut => dest (ring x) s + (ring x).low
  | .stop => dest (ring x) s + (ring x).len

def image (x : Input α s) : State → Image α
  | .old => orig (ring x)
  | .shifted => shifted (ring x)
  | .front => reversed (ring x) 0
  | .back => reversed (ring x) (free (ring x))
  | .done => linear (ring x) (dest (ring x) s)

def values (x : Input α s) : Env Mark State where
  scalar k := (loc x k).toUInt64
  object k := if k = .old then (ring x).image.storage else (image x k).storage
  policy := x.val.policy
  memory _ := x.val.mem
  units := 0
abbrev env (x : Input α s) := (values x).structured
def metrics : Image.Metrics (values (α:=α) (s:=s)) .old α :=
  ⟨fun x => (ring x).image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
theorem stored (x : Input α s) (k : State) : (values x).object k = (image x k).storage := by
  change (if k = .old then _ else _) = _
  split
  · rename_i e
    subst k
    exact (orig_eq x.val.valid).symm
  · rfl
theorem held (x : Input α s) (f : Frame) (h : f.object? i = some (.atom k)) : Image.Holds ((env x).slots f) i (image x k) := by
  left; rw [←stored]; exact (env x).held h
theorem address (x : Input α s) (k) : (env x).number (key k) = (loc x k).toUInt64 := by cases k <;> rfl
theorem place (x : Input α s) : loc x (position s) = dest (ring x) s := by cases s <;> rfl

theorem bounded (x : Input α s) (k) : loc x k < 2^64 := by
  have v : (ring x).Valid := x.val.valid
  have stop := (fits v (path x)).2
  have n := v.bound
  have h := v.head_le
  have size := v.word
  cases k <;> simp only [loc,Ring.high,Ring.low,free] <;> omega

theorem arg (x : Input α s) (f : Frame) (h : f.number? a = some (key k)) :
    Image.Address ((env x).slots f) a (loc x k) :=
  .ofWord (by rw [←address]; exact (env x).arg h) (bounded x k)

def pattern (s : Route) : Pattern Mark (Payload Mark State) where
  args := #[pack .old .head,.vacant,.vacant]
  ok := true
  out := #[finish s,.word (.lit 0),.word (.lit 0)]

private theorem receiver (x : Input α s) : (env x).value (finish s) = some (result (ring x)).owner := by
  have key_ : classify (ring x) = s := x.property
  rw [result,key_]
  by_cases e : s = .keep
  · subst s; rfl
  obtain ⟨here,fit⟩ := fits x.val.valid (path x)
  unfold finish
  rw [if_neg e,Ring.owner,straight x.val.valid here fit]
  cases s <;> rfl

theorem meaning (s : Route) (x : Input α s) : (pattern s).eval (env x) = spec x.val := by
  unfold spec
  rw [←receiver x]; rfl

end Contiguous

end Vive.Core.Reference.Library.WordDeque
