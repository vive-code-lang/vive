-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSliceBounds
import Vive.Core.Reference.Library.Adapter.Reader

/-! split.call grants adjacent children. ranges.call grants two
    intervals in the caller's order. All positions are relative
    to the current parent, which can itself be a borrowed child. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference

inductive Kind where | split | splitChild | ranges | rangesChild | window | windowChild
  deriving DecidableEq, Repr

def Kind.child : Kind → Bool | .splitChild | .rangesChild | .windowChild => true | _ => false
def Kind.splitAt : Kind → Bool | .split | .splitChild => true | _ => false
def Kind.single : Kind → Bool | .window | .windowChild => true | _ => false
def Kind.roles (k : Kind) := if k.single then 1 else 2
def Kind.suffix : Kind → String
  | .split => "_split" | .splitChild => "_split_child" | .ranges => "_ranges" | .rangesChild => "_ranges_child"
  | .window => "_window" | .windowChild => "_window_child"

structure Window where
  first : UInt64
  count : UInt64
  deriving DecidableEq, Repr

def Window.end_ (x : Window) := x.first.toNat + x.count.toNat
def Window.room (x : Window) := x.end_ < UInt64.size
def Window.within (x y : Window) := x.first.toNat ≤ y.first.toNat ∧ y.end_ ≤ x.end_
def Window.apart (x y : Window) := x.end_ ≤ y.first.toNat ∨ y.end_ ≤ x.first.toNat

structure Pair where
  left : Window
  right : Window
  deriving DecidableEq, Repr

def Pair.args (x : Pair) := [x.left.first,x.left.count,x.right.first,x.right.count]
def Pair.separated (pair : Pair) (parent : Window) :=
  parent.within pair.left ∧ parent.within pair.right ∧ pair.left.apart pair.right

inductive Request where
  | split (cut : UInt64)
  | ranges (a b c d : UInt64)
  | window (offset count : UInt64)
  deriving DecidableEq, Repr

def Request.allowed (p : Window) : Request → Prop
  | .split cut => cut ≤ p.count
  | .window a n => a ≤ p.count ∧ n ≤ p.count - a
  | .ranges a b c d => a ≤ b ∧ b ≤ p.count ∧ c ≤ d ∧ d ≤ p.count ∧ (b ≤ c ∨ d ≤ a)

instance : Decidable (Request.allowed p req) := by cases req <;> unfold Request.allowed <;> infer_instance

def Request.windows (p : Window) : Request → Pair
  | .split cut => ⟨⟨p.first,cut⟩,⟨p.first+cut,p.count-cut⟩⟩
  -- The unused interval is empty at the parent origin. Only the selected
  -- window's coordinates appear in the one-child handler's arguments.
  | .window a n => ⟨⟨p.first+a,n⟩,⟨p.first,0⟩⟩
  | .ranges a b c d => ⟨⟨p.first+a,b-a⟩,⟨p.first+c,d-c⟩⟩

def Request.grant (q : Request) (p : Window) := if q.allowed p then some (q.windows p) else none

def Request.intervals (p : Window) (pair : Pair) : Request → Prop
  | .split cut =>
    pair.left.first.toNat = p.first.toNat ∧ pair.left.end_ = p.first.toNat + cut.toNat ∧
    pair.right.first.toNat = pair.left.end_ ∧ pair.right.end_ = p.end_
  | .window a n =>
    pair.left.first.toNat = p.first.toNat + a.toNat ∧ pair.left.end_ = p.first.toNat + a.toNat + n.toNat ∧
    pair.right.first.toNat = p.first.toNat ∧ pair.right.end_ = p.first.toNat
  | .ranges a b c d =>
    pair.left.first.toNat = p.first.toNat + a.toNat ∧ pair.left.end_ = p.first.toNat + b.toNat ∧
    pair.right.first.toNat = p.first.toNat + c.toNat ∧ pair.right.end_ = p.first.toNat + d.toNat

private theorem shift {p : Window} {n : UInt64} (room : p.room) (within : n ≤ p.count) :
    (p.first+n).toNat = p.first.toNat + n.toNat := by
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (UInt64.le_iff_toNat_le.mp within) _) room

theorem Request.exact {p : Window} {req : Request} (room : p.room) (h : req.allowed p) :
    (req.windows p).separated p ∧ req.intervals p (req.windows p) := by
  cases req with
  | split cut =>
    have bound := UInt64.le_iff_toNat_le.mp h
    simp only [windows,intervals,Pair.separated,Window.within,Window.apart,Window.end_,
      shift room h,UInt64.toNat_sub_of_le p.count cut h]
    repeat' constructor <;> try omega
  | window a n =>
    obtain ⟨first,count⟩ := h
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_sub_of_le p.count a first] at count
    simp only [windows,intervals,Pair.separated,Window.within,Window.apart,Window.end_,
      shift room first,UInt64.toNat_zero]
    have bound := UInt64.le_iff_toNat_le.mp first
    repeat' constructor <;> try omega
  | ranges a b c d =>
    obtain ⟨ab,bs,cd,ds,apart⟩ := h
    have as_ : a ≤ p.count := by exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp ab) (UInt64.le_iff_toNat_le.mp bs))
    have cs : c ≤ p.count := by exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp cd) (UInt64.le_iff_toNat_le.mp ds))
    simp only [windows,intervals,Pair.separated,Window.within,Window.apart,Window.end_,
      shift room as_,shift room cs,UInt64.toNat_sub_of_le b a ab,UInt64.toNat_sub_of_le d c cd]
    simp only [UInt64.le_iff_toNat_le] at ab bs cd ds apart
    simp only [true_and,and_true]
    omega

theorem Pair.distinct (pair : Pair) (h : pair.separated p) (i j : Nat)
    (left : i < pair.left.count.toNat) (right : j < pair.right.count.toNat) :
    pair.left.first.toNat + i ≠ pair.right.first.toNat + j := by
  obtain ⟨_,_,bounds⟩ := h
  unfold Window.apart Window.end_ at bounds
  omega

abbrev Fields := Nat → Option Reference.Value

structure Input where
  capacity : Nat
  cells : Array Reference.Value
  child : Window
  a : UInt64
  b : UInt64 := 0
  c : UInt64 := 0
  d : UInt64 := 0
  state : Fields
  policy : RunPolicy
  mem : Memory

def Input.owner (x : Input) := Reference.Value.buffer x.capacity x.cells
def Input.parent (x : Input) (k : Kind) : Window := if k.child then x.child else ⟨0,x.cells.size.toUInt64⟩
def Input.request (x : Input) (k : Kind) :=
  if k.splitAt then Request.split x.a else if k.single then .window x.a x.b else .ranges x.a x.b x.c x.d
def Input.valid (x : Input) (k : Kind) := (x.request k).allowed (x.parent k)
def Input.windows (x : Input) (k : Kind) := (x.request k).windows (x.parent k)
def Input.coordinates (x : Input) (k : Kind) :=
  let w := x.windows k
  if k.single then [w.left.first,w.left.count] else w.args

def Input.direct (x : Input) := {x with child := x.parent .ranges}

def Input.header (x : Input) (k : Kind) :=
  (if k.child then [x.child.first,x.child.count] else []) ++
    (if k.splitAt then [x.a] else if k.single then [x.a,x.b] else [x.a,x.b,x.c,x.d])

def frame (root : Option Reference.Value) (args : List UInt64) (state : Fields) (n : Nat) :=
  (root :: args.map (fun n => some (Reference.Value.word n)) ++ (List.range n).map state).toArray

def Input.args (x : Input) (k : Kind) := frame (some x.owner) (x.header k) x.state
def Input.invoke (x : Input) (k : Kind) := frame (some x.owner) (x.coordinates k) x.state

def Kind.width (k : Kind) := (if k.child then 3 else 1) + (if k.splitAt then 1 else if k.single then 2 else 4)

theorem Input.arity (x : Input) (k : Kind) : (x.args k n).size = k.width + n := by
  cases k <;> simp [args,frame,header,Kind.width,Kind.child,Kind.splitAt,Kind.single] <;> omega

end Vive.Compiler.Correspondence.SlicePair
