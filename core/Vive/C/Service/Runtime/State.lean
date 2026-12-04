-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Journal

/-!
# Physical state of the runtime functions

A FIFO can retain a stale pending word in an empty cell. The full
bit determines its public meaning. Decimal publication operands
refer to immutable literals, so the presence of the pointer and the
natural in its text are distinct.
-/
namespace Vive.C.Service.Runtime

structure Queue where
  tx : Bool := false
  rx : Bool := false
  full : Bool := false
  pending : UInt64 := 0
  journal : Journal := {}
  received : Nat := 0
  deriving DecidableEq, Repr

structure Local where
  closed : Bool := false
  hasLast : Bool := false
  last : UInt64 := 0
  deriving DecidableEq, Repr

structure Publication where
  count : Nat := 0
  first : Option Nat := none
  observed : Option Nat := none
  deriving DecidableEq, Repr

structure Args where
  blocking : Bool := false
  io : Bool := false
  word : UInt64 := 0
  decimal : Nat := 0
  output : Bool := false
  tx : Bool := false
  rx : Bool := false
  alloc : Bool := true
  deriving DecidableEq, Repr

structure Wake where
  monitor : Monitor
  all : Bool
  deriving DecidableEq, Repr

structure Frame where
  args : Args := {}
  queue : Queue := {}
  local_ : Local := {}
  publication : Publication := {}
  ok : Bool := false
  room : Bool := false
  output : Option UInt64 := none
  wakes : List Wake := []
  deriving DecidableEq, Repr

inductive Atom where
  | bit (v : Bool)
  | word (n : UInt64)
  | count (n : Nat)
  | decimal (s : Option Nat)
  deriving DecidableEq, Repr

def Atom.truth : Atom → Bool
  | .bit b => b
  | .word v => v != 0
  | .count n => n != 0
  | .decimal p => p.isSome

def Field.get (f : Frame) : Field → Atom
  | .blocking => .bit f.args.blocking
  | .io => .bit f.args.io
  | .word | .value => .word f.args.word
  | .decimal => .decimal (some f.args.decimal)
  | .hasOut => .bit f.args.output
  | .sending => .bit f.args.tx
  | .receiving => .bit f.args.rx
  | .tx => .bit f.queue.tx
  | .rx => .bit f.queue.rx
  | .full => .bit f.queue.full
  | .pending => .word f.queue.pending
  | .received => .count f.queue.received
  | .peerClosed => .bit f.local_.closed
  | .hasLast => .bit f.local_.hasLast
  | .last => .word f.local_.last
  | .first => .decimal f.publication.first
  | .observed => .decimal f.publication.observed
  | .count => .count f.publication.count
  | .ok => .bit f.ok
  | .room => .bit f.room
  | .output => .word (f.output.getD 0)

def Atom.less : Atom → Atom → Bool
  | .count x,.count y => x < y
  | _,_ => false

def Atom.same : Atom → Atom → Bool
  | .count x,.count y => x == y
  | .word x,.word y => x == y
  | _,_ => false

def Expr.eval (f : Frame) : Expr → Atom
  | .field var => var.get f
  | .number n => .count n
  | .not e => .bit (!(e.eval f).truth)
  | .both x y => .bit ((x.eval f).truth && (y.eval f).truth)
  | .equal x y => .bit ((x.eval f).same (y.eval f))
  | .less x y => .bit ((x.eval f).less (y.eval f))

end Vive.C.Service.Runtime
