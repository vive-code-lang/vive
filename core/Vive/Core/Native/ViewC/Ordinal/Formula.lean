-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Address
import Vive.Core.Optimize.Elision.Form
import Vive.C.Views.Preheader.Schedule

/-! An affine word is a mathematical expression in the frame at
    loop entry plus a signed change per completed lap. Arithmetic
    on it denotes word arithmetic modulo the word range. -/
namespace Vive.Core.Native.ViewC.Ordinal

open Optimizer.Elision (Form Variable)

structure Lane where
  first : Form
  step : Int := 0
  deriving DecidableEq, Repr

namespace Lane

def add (x y : Lane) (k : Int := 1) : Lane := ⟨x.first.plus y.first k,x.step+k*y.step⟩
def constant (z : Int) : Lane := ⟨.literal z,0⟩
def scale (x : Lane) (k : Int) := (constant 0).add x k
def next (x : Lane) := x.add (constant x.step)

end Lane

structure Window where
  span : Loops.Span
  base : Form
  extent : Form

def Window.position (w : Window) : Lane := ⟨(Form.literal w.span.offset).plus w.base w.span.scale,w.span.step⟩

structure Schedule where
  start : Form
  stop : Form
  trip : Loops.Trip
  windows : List Window
  pins : List (Variable × UInt64)

def Schedule.test (l : Schedule) : Lane := ⟨l.start.plus (.literal l.trip.phase),l.trip.step⟩

abbrev Frame := List (Variable × Lane)

def read (f : Frame) : Arg → Option Lane
  | .reg i => f.lookup (.word i)
  | .lit z => some (.constant z.toNat)

inductive Change where
  | assign (a : Arg)
  | add (a b : Arg)
  | sub (a b : Arg)
  | scale (a : Arg) (factor : UInt64)

/-- Interpret a literal as a displacement in wrapping arithmetic.
    When subtracting, normalize its negation first. At 2^63 both
    directions have the same signed displacement. -/
@[inline] def addend (f : Frame) (a : Arg) (subtract := false) : Option Lane :=
  match a with
  | .lit k => some (.constant (if subtract then -(-k).toInt64.toInt else k.toInt64.toInt))
  | _ => read f a

def Change.apply (f : Frame) : Change → Option Lane
  | .assign a => read f a
  | .add a b => do return (← addend f a).add (← addend f b)
  | .sub a b => do return (← addend f a).add (← addend f b true) (-1)
  | .scale a n => do return (← read f a).scale n.toNat

def power (k : UInt64) := (2 ^ (k.toNat % 64) : Nat).toUInt64

def update : Op → Option (Nat × Change)
  | .set i a => some (i,.assign a)
  | .bin .add i a b => some (i,.add a b)
  | .bin .sub i a b => some (i,.sub a b)
  | .bin .mul i a (.lit k) | .bin .mul i (.lit k) a => some (i,.scale a k)
  | .bin .shl i a (.lit k) => some (i,.scale a (power k))
  | _ => none

structure Test where
  left : Arg
  right : Arg
  relation : IR.WordRelation

/-- A memo may keep an invariant symbolic after the count substitutes its guarded value. -/
def Schedule.bound (l : Schedule) (stop : Option Lane) :=
  stop == some ⟨l.stop,0⟩ || l.pins.any fun (v,k) =>
    stop == some ⟨.term v,0⟩ && l.stop == .literal k.toNat

def Test.matches_ (c : Test) (l : Schedule) (f : Frame) :=
  read f c.left == some l.test && l.bound (read f c.right) && c.relation == l.trip.relation

def Test.flip (c : Test) : Test := ⟨c.right,c.left,c.relation.flip⟩

def compare_ (ok : Bool) : Op → Option Test
  | .cmp o a b => some ⟨a,b,o.edge ok⟩
  | _ => none

structure Edge where
  writes : Option (List Nat)
  assign : Option (Nat × Change)
  test : Option Test

def Edge.ofOp (len : Nat) (op : Op) (ok : Bool) : Edge :=
  ⟨Optimizer.Elision.writes .opaque op ok,(update op).filter (·.1 < len),compare_ ok op⟩

def edges (len : Nat) : Instr → List (Nat × Edge)
  | .jump k => [(k,⟨some [],none,none⟩)]
  | .step op y n => [(y,.ofOp len op true),(n,.ofOp len op false)]
  | _ => []

def Edge.applies (e : Edge) (l : Schedule) (f : Frame) :=
  e.test.any fun t => t.matches_ l f || t.flip.matches_ l f

def Edge.result (e : Edge) (f : Frame) (v : Variable) : Option Lane :=
  match e.assign with
  | some (i,w) => if v = .word i then w.apply f else kept
  | none => kept
where
  kept := if e.writes.any fun changed => !changed.contains v.slot then f.lookup v else none

end Vive.Core.Native.ViewC.Ordinal
