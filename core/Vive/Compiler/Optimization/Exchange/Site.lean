-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Entries
import Vive.C.Exchange.Plan
import Vive.Compiler.Optimization.Compaction.Emission
import Vive.C.Resources.Registry
import Vive.Compiler.Rendered.Emitted

/-! The statement expected at a selected transfer site uses the
actual worker's slot homes, word expressions and element type. -/
namespace Vive.Compiler.Optimization.Exchange
open Core Native

inductive Move where
  | swap (left right : Arg)
  | reverse (first count : Arg)
  | exchange (index : Arg) (other : Nat)
  | member (index : Arg) (field other : Nat)
  deriving DecidableEq,Repr

def Move.other : Move → Option Nat
  | .member _ _ k | .exchange _ k => some k
  | _ => none

structure Request where
  store : Nat
  move : Move
  deriving DecidableEq,Repr

def Request.op (q : Request) : Op := match q.move with
  | .swap i j => .swap q.store i j
  | .reverse i n => .reverseRange q.store i n
  | .exchange i other => .exchange q.store i other
  | .member i f other => .exchangeField q.store i f other

def Request.read : Op → Option Request
  | .swap b i j => some ⟨b,.swap i j⟩
  | .reverseRange b i n => some ⟨b,.reverse i n⟩
  | .exchange b i o => some ⟨b,.exchange i o⟩
  | .exchangeField b i f o => some ⟨b,.member i f o⟩
  | _ => none

theorem Request.read_iff {op : Op} : Request.read op = some r ↔ op = r.op := by
  constructor
  · cases op <;> intro h <;> cases h <;> rfl
  · intro h; rw [h]
    obtain ⟨b,k⟩ := r
    cases k <;> rfl

structure Site where
  request : Request
  yes : Nat
  no : Nat
  deriving DecidableEq,Repr

def Site.read : Instr → Option Site
  | .step op yes no => (Request.read op).map (⟨·,yes,no⟩)
  | _ => none

def sites (q : CheckedProc) := Analysis.Indexed.entries q.code Site.read

def arg := Compaction.position
def place (e : Emitter) (slot : Nat) := C.Scalar.Parser.parsePlace (e.place slot)

inductive Storage where
  | vector | slots | fixed (n : Nat)
  deriving DecidableEq,Repr

def Storage.ty (e : Ty) : Storage → Ty | .vector => .buf e | .slots => .slots e | .fixed n => .array n e
def storage? : Ty → Option (Storage × Ty)
  | .buf t => some (.vector,t)
  | .slots t => some (.slots,t)
  | .array n t => some (.fixed n,t)
  | _ => none

def anchor (e : Emitter) (pc : Nat) (a b : Arg) : Option C.Exchange.Anchor := do
  let some (i,n) := RelativeIndices.span? e.proc e.valueInputs pc a b | return none
  return some (← arg e i,← arg e n)

def Move.action (m : Move) (e : Emitter) (pc : Nat) (k : Storage) : Option C.Exchange.Action := do
  match m,k with
  | .swap i j,.vector => return .swap (← arg e i) (← arg e j) (← anchor e pc i j)
  | .reverse i n,.vector => return .reverse (← arg e i) (← arg e n)
  | .exchange i o,.fixed n => return .exchange (← arg e i) (← place e o) (some n)
  | .exchange i o,.vector => return .exchange (← arg e i) (← place e o) none
  | .member i f o,.slots => return .field (← arg e i) f (← place e o)
  | _,_ => none

structure Plan where
  storage : Storage
  elem : Ty
  expected : C.Exchange.Plan

def Request.plan? (q : Request) (e : Emitter) (pc : Nat) : Option Plan := do
  let (k,elem) ← storage? (← e.proc.decl.slots[q.store]?).ty
  return ⟨k,elem,⟨← place e q.store,e.layout.ctype elem,← q.move.action e pc k⟩⟩

def declarations (product : Rendered.Emitted l) := (C.Resources.read product.unit.declarations).types

end Vive.Compiler.Optimization.Exchange
