-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Storage
import Vive.Core.Reference.Library.WordVector.Read.Query
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Landing

/-! The scan has three cases at its loop head. Before the mathematical
    first match, the indexed read succeeds and compares unequal. At
    the boundary it either matches or exhausts the live prefix. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Find
open Adapter

inductive Phase where | setup | prior | hit | end_
  deriving DecidableEq

def Phase.condition (r : Request) (i : Nat) : Phase → Prop
  | .setup => i = 0
  | .prior => i < r.vec.position r.key
  | .hit => i = r.vec.position r.key ∧ i < r.vec.len
  | .end_ => i = r.vec.position r.key ∧ i = r.vec.len

structure Sample (s : Phase) where
  r : Request
  i : Nat
  saved : Slots
  claim : s.condition r i

variable {s : Phase}

def Phase.inside : Phase → Bool | .prior | .hit => true | _ => false

theorem Sample.live (x : Sample s) (h : s.inside) : x.i < x.r.vec.len := by
  have p := x.claim
  cases s
  case prior => exact Nat.lt_of_lt_of_le p (x.r.vec.position_le _)
  case hit => exact p.2
  all_goals contradiction

theorem Sample.size (x : Sample s) : x.i ≤ x.r.vec.len := by
  have cond := x.claim
  cases s
  case setup => rw [show x.i = 0 from cond]; exact Nat.zero_le _
  case end_ => exact Nat.le_of_eq cond.2
  all_goals exact Nat.le_of_lt (x.live rfl)

theorem Sample.fit (x : Sample s) : x.i < 2^64 := Nat.lt_of_le_of_lt x.size x.r.valid.length

def Sample.item (x : Sample s) := x.r.vec.items[x.i]?.getD 0

theorem Sample.cell (x : Sample s) (live : s.inside) : x.r.vec.items[x.i]? = some x.item := by
  have lt : x.i < x.r.vec.items.size := x.live live
  simp [item,getElem?_pos x.r.vec.items x.i lt]

theorem Sample.match_ (x : Sample s) (live : s.inside) : IR.Cmp.eq.eval x.item x.r.key = (s == .hit) := by
  have cell := x.cell live
  have cond := x.claim
  cases s
  case prior =>
    have ne : x.item ≠ x.r.key := fun h => x.r.vec.earlier cond (by rw [cell,h])
    exact Bool.eq_false_iff.mpr (fun h => ne (eq_of_beq h))
  case hit =>
    have eq := x.r.vec.match_at (cond.1 ▸ cond.2)
    have pos := cond.1
    rw [←pos,cell] at eq
    simp [IR.Cmp.eval,Option.some.inj eq]
  all_goals contradiction

inductive Mark where | key | len | pos | next | cell
  deriving DecidableEq

abbrev Frame := Structured Mark Unit
def ref : Symbol Mark (Payload Mark Unit) := .object (.ref (.atom ()))
def reg (r : Mark) : Symbol Mark (Payload Mark Unit) := .word (.ref r)

def slots (r : Request) (i : Nat) : Env Mark Unit where
  scalar
    | .key => r.key
    | .len => r.vec.len.toUInt64
    | .pos => i.toUInt64
    | .next => (i+1).toUInt64
    | .cell => r.vec.items[i]?.getD 0
  object _ := r.vec.owner
  memory _ := r.mem
  policy := r.policy

def values (x : Sample s) := {slots x.r x.i with saved:=x.saved}
abbrev env (x : Sample s) := (values x).structured

private theorem gate (x : Sample s) (loop : s ≠ .setup) :
    IR.Cmp.lt.eval x.i.toUInt64 x.r.vec.len.toUInt64 = s.inside := by
  rw [cmp_lt x.fit x.r.valid.length]
  cases s
  case setup => contradiction
  case end_ => rw [x.claim.2]; simp [Phase.inside]
  all_goals exact decide_eq_true (x.live rfl)

private theorem no_wrap (x : Sample s) (go : s.inside) : IR.Cmp.le.eval x.i.toUInt64 (x.i+1).toUInt64 = true := by
  have fit := x.r.valid.length
  have lt := x.live go
  rw [cmp_le x.fit (show x.i+1 < 2^64 by omega)]
  simp

private def compare (s : Phase) (f : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env (s := s)) f a b) := match f,a,b with
  | .lt,.ref .pos,.ref .len => if h : s ≠ .setup then some ⟨s.inside,fun x => gate x h⟩ else none
  | .eq,.ref .cell,.ref .key => if h : s.inside then some ⟨s == .hit,fun x => x.match_ h⟩ else none
  | .eq,.ref .key,.ref .cell => if h : s.inside then some ⟨s == .hit,fun x => by
    change (x.r.key == x.item) = _
    rw [BEq.comm]
    exact x.match_ h⟩ else none
  | .le,.ref .pos,.lit n =>
    if h : s.inside ∧ 2^64-2 ≤ n.toNat then some ⟨true,fun x => by
      change IR.Cmp.le.eval x.i.toUInt64 n = true
      have lt := x.live h.1
      have fit := x.r.valid.length
      simp only [IR.Cmp.eval,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' x.fit]
      omega⟩ else none
  | .le,.ref .pos,.ref .next => if h : s.inside then some ⟨true,fun x => no_wrap x h⟩ else none
  | _,_,_ => none

private def primitive (s : Phase) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env (s := s)) op f m) := match op with
  | .len dst i =>
    if h : f[i]? = some ref then
      some ⟨true,f.set! dst (reg .len),m,fun x => by
        have view : Buffer.Holds ((env x).slots f) i x.r.vec := .inr ((env x).live h rfl)
        dsimp only
        rw [view.len_op,Env.put]; rfl⟩
    else none
  | .borrowCell dst i j =>
    if h : f[i]? = some ref ∧ f.number? j = some (.ref .pos) ∧ s.inside then
      let val := Payload.ref (.word (.ref Mark.cell))
      some ⟨true,f.set! dst (.object val),m,fun x => by
        have view : Buffer.Holds ((env x).slots f) i x.r.vec := .inr ((env x).live h.1 rfl)
        have ix : readArg ((env x).slots f) j = .ok x.i.toUInt64 := (env x).arg h.2.1
        dsimp only
        rw [view.borrow ix,UInt64.toNat_ofNat_of_lt' x.fit,x.cell h.2.2,Env.put]; rfl⟩
    else none
  | op => structured? values op f m

def reader (p : Checked) (s : Phase) : Reader (env (s := s)) p where
  compare := compare s
  calculate f a b := match f,a,b with
    | .add,.ref .pos,.lit n => if h : n = 1 then some ⟨.ref .next,fun x => by
      subst n
      exact (UInt64.ofNat_add x.i 1).symm⟩ else none
    | _,_,_ => none
  primitive := primitive s

end Find

end Vive.Core.Reference.Library.WordVector
