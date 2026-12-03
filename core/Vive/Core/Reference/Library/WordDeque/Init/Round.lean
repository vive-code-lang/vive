-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Init.Model
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Each nonterminal round doubles a positive width. The remaining
    number of representable powers bounds the initial allocation loop. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Init
open Adapter

namespace Round

inductive Event where | issue (grant : Bool) | stop | double
  deriving DecidableEq

inductive Phase where | start (zero : Bool) | search (e : Event)
  deriving DecidableEq
def Phase.all : List Phase :=
  [.start true,.start false,.search (.issue false),.search (.issue true),.search .stop,.search .double]
theorem Phase.covers (s : Phase) : s ∈ Phase.all := by
  cases s with
  | start b => cases b <;> decide
  | search e => cases e <;> first | decide | (rename_i b; cases b <;> decide)

structure Point where
  r : Request
  level : Nat
  valid : level ≤ 63

namespace Point
def start (r : Request) : Point := ⟨r,0,by decide⟩
def next (x : Point) (ok : x.level < 63) : Point := ⟨x.r,x.level+1,ok⟩
def size (x : Point) := 2^x.level
def value (x : Point) := seek x.r.capacity.toNat x.level (64-x.level)
def enough (x : Point) := x.r.capacity.toNat ≤ x.size
instance (x : Point) : Decidable x.enough := inferInstanceAs (Decidable (_ ≤ _))
def grant (x : Point) := (x.r.alloc x.size).1
def event (x : Point) := if x.enough then Event.issue x.grant else if x.level < 63 then .double else .stop

def assigned (x : Point) : Phase → Option Nat | .start _ => x.r.width | .search _ => x.value
def current (x : Point) : Phase → Nat | .start _ => 0 | .search _ => x.size
def remaining (x : Point) : Phase → Nat | .start _ => 65 | .search _ => 64-x.level
def compatible (x : Point) : Phase → Prop
  | .start b => decide (x.r.capacity.toNat = 0) = b
  | .search e => x.event = e

theorem fit (x : Point) : x.size < 2^64 := Nat.pow_lt_pow_of_lt (by decide) (by have := x.valid; omega)
theorem can_double (x : Point) : x.size ≤ 9223372036854775807 ↔ x.level < 63 := by
  have h : 2^x.level < 2^63 ↔ x.level < 63 := Nat.pow_lt_pow_iff_right (by decide)
  unfold size; omega

theorem read (x : Point) : x.value = if x.enough then some x.size else seek x.r.capacity.toNat (x.level+1) (63-x.level) := by
  have len := x.valid
  unfold value; rw [show 64-x.level = (63-x.level)+1 by omega,seek]; rfl

theorem issue {x : Point} (h : x.event = .issue b) : x.enough ∧ x.grant = b := by
  unfold event at h
  split at h
  · cases h; exact ⟨by assumption,rfl⟩
  · split at h <;> contradiction

theorem stopped {x : Point} (h : x.event = .stop) : ¬x.enough ∧ x.level = 63 := by
  unfold event at h
  have lt := x.valid
  split at h
  · contradiction
  · split at h <;> first | contradiction | exact ⟨by assumption,by omega⟩

theorem twice {x : Point} (h : x.event = .double) : ¬x.enough ∧ x.level < 63 := by
  unfold event at h
  split at h
  · contradiction
  · split at h <;> first | contradiction | exact ⟨by assumption,by assumption⟩
end Point

abbrev Input (s : Phase) := {x : Point // x.compatible s}
def begin_ (r : Request) : Input (.start (decide (r.capacity.toNat = 0))) := ⟨Point.start r,rfl⟩
def sample (x : Point) : Input (.search x.event) := ⟨x,rfl⟩
inductive Mark where | cap | size | bigger
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Unit)
abbrev Frame := Structured Mark Unit
def reg (k : Mark) : Slot := .word (.ref k)
def lit (n : UInt64) : Slot := .word (.lit n)
def deq : Slot := .object (.tuple [.atom (),.word (.lit 0)])
def values (x : Input k) : Env Mark Unit where
  scalar
    | .cap => x.val.r.capacity
    | .size => x.val.size.toUInt64
    | .bigger => (2^(x.val.level+1)).toUInt64
  object _ := (Ring.empty (x.val.current k)).image.storage
  policy := x.val.r.policy
  memory i := if i = 0 then x.val.r.mem else (x.val.r.alloc (x.val.current k)).2

abbrev env (x : Input k) := (values x).structured

def initial : Flow.Site Frame Nat := ⟨0,#[.vacant,reg .cap,.vacant,.vacant,.vacant],0⟩
def round (size : Slot) : Flow.Site Frame Nat := ⟨4,#[.vacant,reg .cap,.vacant,lit 0,size],0⟩
def done (b : Bool) (m : Nat) : Flow.Target Frame Nat := .done ⟨b,#[if b then deq else .vacant,reg .cap],m⟩
def attempt (r : Request) (choice : Option Nat) : Flow.End Slots Memory :=
  let (v,m) := r.make choice
  ⟨v.isSome,#[v.map Ring.owner,word r.capacity],m⟩

def scheme : Flow.Scheme Input Mark (Payload Mark Unit) where
  world _ := env
  site | .start _ => initial | .search _ => round (reg .size)
  result k x := attempt x.val.r (x.val.assigned k)
  potential k x := x.val.remaining k
  target
    | .start true => done true 1
    | .start false => .more (round (lit 1))
    | .search (.issue b) => done b 1
    | .search .stop => done false 0
    | .search .double => .more (round (reg .bigger))

theorem sound : scheme.sound := by
  intro k x
  cases k with
  | start b =>
    cases b
    · have nz : x.val.r.capacity.toNat ≠ 0 := of_decide_eq_false x.property
      refine ⟨⟨_,sample (Point.start x.val.r)⟩,rfl,?_,rfl,Nat.le_refl _⟩
      change attempt _ _ = attempt x.val.r x.val.r.width
      rw [Request.width,choice,if_neg nz]; rfl
    · have z : x.val.r.capacity.toNat = 0 := of_decide_eq_true x.property
      refine ⟨?_,by change 1 ≤ 65; decide⟩
      change attempt x.val.r x.val.r.width = _
      rw [Request.width,choice,if_pos z]; rfl
  | search e =>
    have bound : 1 ≤ 64-x.val.level := by have := x.val.valid; omega
    cases e with
    | issue b =>
      obtain ⟨yes,grant⟩ := Point.issue x.property
      refine ⟨?_,bound⟩
      change attempt x.val.r x.val.value = _
      rw [Point.read,if_pos yes]
      unfold Point.grant at grant
      simp only [attempt,Request.make,grant]
      cases b <;> rfl
    | stop =>
      obtain ⟨no,top⟩ := Point.stopped x.property
      refine ⟨?_,bound⟩
      change attempt x.val.r x.val.value = _
      rw [Point.read,if_neg no,top]; rfl
    | double =>
      obtain ⟨no,below⟩ := Point.twice x.property
      refine ⟨⟨_,sample (x.val.next below)⟩,rfl,?_,rfl,?_⟩
      · change attempt x.val.r (x.val.next below).value = attempt x.val.r x.val.value
        rw [Point.read x.val,if_neg no]
        have same : (x.val.next below).value = seek x.val.r.capacity.toNat (x.val.level+1) (63-x.val.level) := by
          simp only [Point.value,Point.next,show 64-(x.val.level+1) = 63-x.val.level by omega]
        rw [same]
      · change 1+(64-(x.val.level+1)) ≤ 64-x.val.level; omega
end Round

end Init

end Vive.Core.Reference.Library.WordDeque
