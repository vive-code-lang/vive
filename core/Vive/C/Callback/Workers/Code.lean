-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Storage

/-! Statements for a generated callback worker or enclosing client. Word expressions have uint64_t operands, including the 64-bit size_t length of a byte descriptor. An exceptional call carries its actual third continuation. -/
namespace Vive.C.Callback.Workers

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

namespace Parser

def read (vars : Frame) (p : Scalar.Place) : Option Term := do
  if let .field base "len" := p then
    let view ← object vars base
    guard (view.shape == .bytes)
    return .length view.start
  let src ← object vars p
  guard (src.shape == .word)
  return .cell src.start

def term (vars : Frame) : Scalar.Expr → Option Term
  | .literal ty (.ofNat n) => do
    guard (ty == .u64 && n < 2^64)
    return .word n.toUInt64
  | .load (.outer p) => read vars p
  | .binary .add a b => do return .plus (← term vars a) (←term vars b)
  | .binary .mul a b => do return .times (← term vars a) (←term vars b)
  | _ => none

def assignment (vars : Frame) (action : Scalar.Action) : Option Assignment := do
  let .assign (.outer dst) rhs := action | none
  let out ← object vars dst
  guard out.mutable_
  if out.shape == .unused && rhs == .literal .int 0 then return (out.start,.word 0)
  if let .record alias 1 := out.shape then
    let .load (.outer address) := rhs | none
    let src ← object vars address
    guard (src.shape == .record alias 1)
    return (out.start,.cell src.start)
  guard (out.shape == .word)
  return (out.start,←term vars rhs)

def copies (dst src : Nat) (shape : Shape) := (List.range shape.width).map fun i => (dst+i,Term.cell (src+i))

private def assignments (vars : Frame) (action : Scalar.Action) : Option (List Assignment) := do
  if let some single := assignment vars action then return [single]
  let .assign (.outer p) (.load (.outer q)) := action | none
  let dst ← object vars p
  let src ← object vars q
  guard (dst.mutable_ && dst.shape == src.shape && (dst.shape matches .buffer | .aggregate .. | .whole ..))
  return copies dst.start src.start dst.shape

def fragment (vars : Frame) (f : Scalar.Fragment) : Option Block := do
  guard f.declarations.isEmpty
  if let [.branch (.binary op a b) yes] := f.body then
    let p ← match op with | .lt => some Predicate.lt | .le => some Predicate.le | .eq => some Predicate.eq | _ => none
    return .branch p (←term vars a) (←term vars b) yes f.next
  return .set (← f.body.mapM (assignments vars)).flatten f.next

def call (vars : Frame) (s : Scalar.Invocation) (fault : Option String) : Option Block := do
  let slots ← s.args.mapM (actual vars)
  guard (separate slots)
  return .call ⟨⟨s.symbol,slots,s.yes,s.no⟩,fault,none⟩

end Parser

end Vive.C.Callback.Workers
