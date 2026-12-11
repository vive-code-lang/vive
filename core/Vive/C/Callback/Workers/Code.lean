-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Syntax
import Vive.C.Scalar.Syntax

/-! Physical cells and control flow of a parsed callback worker or
enclosing client. The evaluator acts on this program independently
of the C grammar. An exceptional call has a third continuation. -/
namespace Vive.C.Callback.Workers

inductive Part where
  | word | buffer | whole (name : String)
  deriving Repr, DecidableEq

def Part.width : Part → Nat | .buffer => 3 | _ => 1

/-- Supported referent observations. For a record, only its first
    uint64_t member is read. A separate opaque item is passed but
    never dereferenced. -/
inductive Target where
  | word
  | record (name : String)
  | opaque (name : String)
  deriving Repr, DecidableEq

inductive Shape where
  | word
  | bytes
  | record (alias : String) (members : Nat)
  | buffer
  | aggregate (alias : String) (parts : List Part)
  | whole (alias : String)
  | tagged (alias payload : String)
  | box (alias inner : String)
  | ref (alias : String) (target : Target)
  | slice
  | unused
  deriving Repr, DecidableEq

def Shape.width : Shape → Nat
  | .buffer => 3
  | .aggregate _ fields => (fields.map Part.width).sum
  | .slice | .tagged .. => 2
  | .record _ n => max 1 n
  | _ => 1

structure Mode where
  shape : Shape
  pointer : Bool
  deriving Repr, DecidableEq

structure Actual where
  mode : Mode
  start : Nat
  deriving Repr, DecidableEq

/-- The enclosing value provides the initial cell of each field.
    A restricted actual reserves its entire range. -/
def Actual.cells (v : Actual) := (List.range v.mode.shape.width).map (fun i => (v.mode.pointer,v.start+i))
def width (args : List Mode) := (args.map (·.shape.width)).sum
def addresses (args : List Actual) := args.flatMap Actual.cells
def separate (args : List Actual) := decide (((addresses args).filter Prod.fst).map Prod.snd).Nodup

inductive Term where
  | word (n : UInt64)
  | cell (index : Nat)
  | length (index : Nat)
  | plus (x y : Term)
  | times (x y : Term)
  deriving Repr, DecidableEq

inductive BufferOp where
  | init | put | take | release
  deriving Repr, DecidableEq

structure Call extends Scalar.Invocation Actual where
  fault : Option String
  buffer : Option BufferOp := none
  deriving Repr, DecidableEq

def Call.exit (s : Call) : Status → String
  | .failure => s.no
  | .success => s.yes
  | .fault => s.fault.getD s.yes

structure Arm where
  symbol : String
  args : List Actual
  deriving Repr, DecidableEq

structure Fork where
  left : Arm
  right : Arm
  declined : String
  both : String
  leftOnly : String
  rightOnly : String
  neither : String
  deriving Repr, DecidableEq

def Fork.next (f : Fork) (a b : Bool) :=
  if a then (if b then f.both else f.leftOnly) else if b then f.rightOnly else f.neither

abbrev Assignment := Nat × Term

inductive Predicate where
  | lt | le | eq
  deriving Repr, DecidableEq

def Predicate.holds (p : Predicate) (v w : UInt64) :=
  match p with | .lt => decide (v < w) | .le => decide (v ≤ w) | .eq => v == w

inductive Block where
  | ret (code : Status)
  | set (writes : List Assignment) (target : String)
  | borrow (dst src : Nat) (target : String)
  | head (dst view : Nat) (yes no : String)
  | branch (p : Predicate) (x y : Term) (yes no : String)
  | extract (tagSlot : Nat) (tag : UInt64) (dst : Nat) (yes : String) (no : Option String)
  | call (s : Call)
  | fork (f : Fork)
  deriving Repr, DecidableEq

structure Code where
  syntax_ : Scalar.Worker Block Formal
  modes : List Mode
  extent : Nat
  exceptional : Bool
  deriving Repr, DecidableEq

abbrev Program := List Code

def find (p : Program) (name : String) := p.find? (·.syntax_.name == name)
def budget (p : Program) := (p.map (·.syntax_.blocks.length)).sum

end Vive.C.Callback.Workers
