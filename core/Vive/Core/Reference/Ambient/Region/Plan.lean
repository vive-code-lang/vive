-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Service
import Vive.IEEE.Ambient.Reduction
import Vive.IEEE.Ambient.Reduction.Translation

/-!
# A counted reduction over read-only Core byte views

Each lane has a view, a byte layout and the slots used to compute
its offset, read its representation and construct its floating
value. The arguments describe the incoming slots, including the
vacant destination. Reads and publication are independent of
machine labels. The mathematical iteration bound is exclusive.
-/

namespace Vive.Core.Reference.Ambient.Region

open IEEE
open IEEE.Ambient (bits wordBits)

inductive PortKind where
  | view
  | edit
  | word
  | scalar
  | empty
  deriving Repr, DecidableEq

inductive Seed where
  | scalar (i : Nat)
  | bits (src : Arg)
  deriving Repr, DecidableEq

structure Grid where
  row : Nat
  cols : Nat
  base : Nat
  pos : Nat
  deriving Repr, DecidableEq

open IEEE.Ambient.Reduction (Translation)

inductive Address where
  | direct
  | row (grid : Grid)
  | shifted (t : Translation)
  deriving Repr, DecidableEq

def Address.ofShift (t : Option Translation) := t.elim Address.direct Address.shifted

structure Lane where
  view : Nat
  layout : ByteLayout
  offset : Nat
  raw : Nat
  value : Nat
  path : Address
  deriving Repr, DecidableEq

structure Plan where
  p : Precision
  expression : Expression
  args : List PortKind
  lanes : List Lane
  captured : List Nat
  seed : Seed
  initial : Arg
  limit : Nat
  counter : Nat
  accumulator : Nat
  next : Nat
  output : Nat
  typed : Bool
  row : Option Nat

structure Input where
  words : Nat → UInt64
  views : Nat → ByteView
  mem : Memory
  row : UInt64

def Input.word (x : Input) : Arg → UInt64
  | .lit n => n
  | .reg i => x.words i

def Input.seed (x : Input) (p : Precision) : Seed → Raw p
  | .scalar i => bits p (x.words i)
  | .bits a => bits p (x.word a)

def Plan.seedFits (d : Plan) (x : Input) :=
  match d.seed with
  | .scalar _ => True
  | .bits a => (x.word a).toNat < 2^d.p.width

def Grid.start (g : Grid) (x : Input) := x.row * x.words g.cols

def Lane.address (lane : Lane) (x : Input) (i : UInt64) :=
  match lane.path with
  | .direct => i
  | .row t => t.start x + i
  | .shifted t => t.eval x.words i

def Lane.point (lane : Lane) (x : Input) (i : Nat) :=
  match lane.path with
  | .direct => i
  | .row t => (t.start x + i.toUInt64).toNat
  | .shifted t => (t.eval x.words i.toUInt64).toNat

def Lane.word (s : Lane) (x : Input) (index : Nat) :=
  (x.views s.view).wordAt x.mem (s.point x index * s.layout.bytes) s.layout

def Plan.samples (d : Plan) (x : Input) (i : Nat) :=
  d.lanes.map (·.word x i) ++ d.captured.map (fun i => wordBits (bits d.p (x.words i)))

def Plan.operation (d : Plan) : IEEE.Ambient.Formula.Program :=
  ⟨.driver,d.p,List.replicate (1 + (d.lanes.length + d.captured.length)) (.fp d.p),[d.expression],[.number]⟩

def Plan.sum (d : Plan) (x : Input) (h : IEEE.Ambient.Formula.Host σ) :=
  let start := (x.word d.initial).toNat
  IEEE.Ambient.Reduction.fold h d.p d.expression (d.samples x) start (x.seed d.p d.seed) ((x.words d.limit).toNat - start)

def Plan.outputs (d : Plan) (v : Raw d.p) : Value :=
  if d.typed then .fp d.p v else .word (wordBits v)

def Plan.ids (d : Plan) := (d.accumulator :: (d.lanes.map Lane.value ++ d.captured)) ++ [d.next]

def Lane.fits (s : Lane) (p : Precision) (x : Input) (i : UInt64) :=
  s.layout.bytes < 2^64 ∧ s.point x i.toNat * s.layout.bytes < 2^64 ∧
  s.point x i.toNat * s.layout.bytes + s.layout.bytes ≤ (x.views s.view).length ∧
  (s.word x i.toNat).toNat < 2^p.width

structure Ready (d : Plan) (x : Input) : Prop where
  seed : d.seedFits x
  read : ∀ i, x.word d.initial ≤ i → i < x.words d.limit → ∀ s ∈ d.lanes, s.fits d.p x i

end Vive.Core.Reference.Ambient.Region
