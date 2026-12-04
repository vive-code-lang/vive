-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Region.Plan

/-!
# Named values at the boundaries of a reduction

Static facts identify positions whose value is needed by a
subsequent operation. Their interpretations may depend on the
input frame, current index and accumulator. The loop back edge
has the original input arguments, the next index, the new
accumulator and a vacant destination for the provider reply.
-/

namespace Vive.Core.Reference.Ambient.Region

open IEEE
open IEEE.Ambient (bits wordBits)

inductive Atom where
  | view (i : Nat)
  | word (i : Nat)
  | scalar (i : Nat)
  | vacant
  | index
  | advance
  | row
  | rowNext
  | shifted (t : IEEE.Ambient.Reduction.Translation)
  | base (g : Grid)
  | pos (g : Grid)
  | offset (s : Lane)
  | resultOffset (width : UInt64)
  | before (s : Lane)
  | headBits (s : Lane)
  | carrier
  | raw (s : Lane)
  | sample (s : Lane)
  | sum
  | published
  deriving Repr, DecidableEq

structure Point (d : Plan) where
  x : Input
  i : UInt64
  value : Raw d.p

def Atom.eval (ctx : Point d) : Atom → Option Value
  | .view i => some (.byteView (ctx.x.views i))
  | .word i => some (.word (ctx.x.words i))
  | .scalar i => some (.fp d.p (bits d.p (ctx.x.words i)))
  | .vacant => none
  | .index => some (.word ctx.i)
  | .advance => some (.word (ctx.i+1))
  | .row => some (.word ctx.x.row)
  | .rowNext => some (.word (ctx.x.row+1))
  | .shifted t => some (.word (t.eval ctx.x.words ctx.i))
  | .base g => some (.word (g.start ctx.x))
  | .pos g => some (.word (g.start ctx.x+ctx.i))
  | .offset s => some (.word (s.address ctx.x ctx.i * s.layout.bytes.toUInt64))
  | .resultOffset w => some (.word (ctx.x.row*w))
  | .headBits s => some (.word (s.word ctx.x 0))
  | .before s => some (.fp d.p (bits d.p (s.word ctx.x 0)))
  | .carrier => some (.word (wordBits ctx.value))
  | .raw s => some (.word (s.word ctx.x ctx.i.toNat))
  | .sample s => some (.fp d.p (bits d.p (s.word ctx.x ctx.i.toNat)))
  | .sum => some (.fp d.p ctx.value)
  | .published => some (d.outputs ctx.value)

abbrev Name := Nat × Atom
abbrev Facts := List Name

def Facts.put (xs : Facts) (value : Name) := value :: xs.filter (·.1 != value.1)

def Holds (ctx : Point d) (s : Slots) (facts : Facts) := ∀ x ∈ facts, s[x.1]? = some (x.2.eval ctx)

def PortKind.tag (k : PortKind) (i : Nat) : Atom :=
  match k with
  | .view | .edit => .view i
  | .word => .word i
  | .scalar => .scalar i
  | .empty => .vacant

def Plan.ports (d : Plan) : Facts := d.args.zipIdx.map fun (k,i) => (i,k.tag i)

def Plan.start (d : Plan) (x : Input) : Point d := ⟨x,x.word d.initial,x.seed d.p d.seed⟩

def Plan.arguments (d : Plan) (x : Input) : Slots :=
  (d.ports.map (fun pair => pair.2.eval (d.start x))).toArray

def Plan.intro (d : Plan) : Facts := (d.next,Atom.vacant) :: d.ports

def Plan.context (d : Plan) : Facts := d.ports ++ (d.row.map fun i => (i,Atom.row)).toList

def Plan.bound (d : Plan) : Facts := (d.next,Atom.vacant) :: d.context

def Plan.invariant (d : Plan) (counter := Atom.index) : Facts :=
  (d.counter,counter) :: (d.accumulator,.sum) :: d.bound

def Plan.observation (d : Plan) : Facts := d.ports.put (d.output,Atom.published)

def Plan.pending (d : Plan) : Facts :=
  d.lanes.map (fun s => (s.value,.sample s)) ++ d.captured.map (fun i => (i,.scalar i))

def Plan.kept (d : Plan) : Facts := (d.counter,Atom.index) :: d.pending ++ d.context

def Plan.request (d : Plan) : Facts := (d.accumulator,Atom.sum) :: (d.next,Atom.vacant) :: d.kept

def Plan.response (d : Plan) : Facts := (d.next,Atom.sum) :: d.kept

end Vive.Core.Reference.Ambient.Region
