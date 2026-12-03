-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Into.Model
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Model the discard loop at its call to the next-element worker.
    Each successful step retains the tail in the iterator and settles
    one scalar. The final release accounts for the backing once. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Into
open Adapter

def live (r : Request) := decide (r.deq.len ≠ 0)
abbrev Input := Sample live
def choose (r : Request) : Input (live r) := ⟨r,rfl⟩
theorem nz (x : Input true) : x.val.deq.len ≠ 0 := of_decide_eq_true x.property
theorem zero (x : Input false) : x.val.deq.len = 0 := Classical.byContradiction (of_decide_eq_false x.property)

inductive Mark where | head | inc | len | cap | word
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Bool)
abbrev Frame := Structured Mark Bool
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (k : Mark) : Slot := .word (.ref k)
def source : Payload Mark Bool := .tuple [.atom false,.word (.ref .head)]
def initial : Payload Mark Bool := .tuple [source]
def after : Payload Mark Bool := .tuple [.tuple [.atom true,.word (.ref .inc)]]

def values (charge : Bool) (x : Input s) : Env Mark Bool where
  scalar
    | .head => x.val.deq.head.toUInt64 | .inc => (next x.val).deq.head.toUInt64
    | .len => x.val.deq.len.toUInt64 | .cap => x.val.deq.cap.toUInt64 | .word => item x.val
  object target := if target then (next x.val).deq.image.storage else x.val.deq.image.storage
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else x.val.deq.disposed x.val.mem
  units := if charge then x.val.deq.len else 0

abbrev env (charge : Bool) (x : Input s) := (values charge x).structured
def intake : Frame := #[.object initial,.vacant]
def popped (s : Bool) : Frame := if s then #[.object after,reg .word] else intake

theorem returns (x : Input s) : (env false x).slots (popped s) = step.rawOut x.val ∧
    (step.observed x.val).isSome = s := by
  cases s
  · have z := zero x
    simp only [Pop.Operation.rawOut,Pop.Operation.observed,Ring.empty_observation z,Pop.Operation.returned,
      Pop.Operation.updated,Ring.pop,z,↓reduceIte]
    exact ⟨rfl,rfl⟩
  · have ok := nz x
    simp only [Pop.Operation.rawOut,Pop.Operation.observed,Ring.live_observation ok]
    exact ⟨rfl,rfl⟩

def scheme : Flow.Scheme Input Mark (Payload Mark Bool) where
  world _ := env false
  site _ := ⟨0,intake,0⟩
  result _ x := ⟨true,#[none],x.val.deq.disposed x.val.mem⟩
  potential _ x := x.val.deq.len+1
  target b := if b then .more ⟨0,#[.object after,.vacant],0⟩ else .done ⟨true,#[.vacant],1⟩

theorem sound : scheme.sound := by
  intro s x
  cases s
  · exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
  · refine ⟨⟨_,choose (next x.val)⟩,rfl,?_,rfl,?_⟩
    · exact congrArg (Flow.End.mk true #[none]) (disposed x.val)
    · have positive := nz x
      change 1+((next x.val).deq.len+1) ≤ x.val.deq.len+1
      rw [next_len]; omega

def pattern : Operation → Pattern Mark (Payload Mark Bool)
  | .construct => ⟨#[.object source,.vacant],true,#[.vacant,.object (.tuple [.word (.lit 0),initial])],0⟩
  | .len => ⟨#[.object initial,.vacant,.vacant],true,#[.object initial,lit 0,reg .len],0⟩
  | .discard => ⟨#[.object initial,.vacant,.vacant],true,#[.vacant,lit 0,lit 0],1⟩

end Into

end Vive.Core.Reference.Library.WordDeque
