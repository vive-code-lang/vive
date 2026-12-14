-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Core.IR.WordEquality
import Vive.Core.Result

/-! A source action refers to a literal or the result of an earlier action.
    Both expression readers use the same ordered arithmetic guards. -/
namespace Vive.Compiler.Correspondence
open Core

inductive Symbol where
  | vacant
  | word (w : UInt64)
  | value (event position : Nat)
  deriving Inhabited, DecidableEq

inductive Action where
  | divide (a b : Symbol)
  | binary (op : IR.Bin) (a b : Symbol)
  | test (cmp : IR.Cmp) (a b : Symbol)
  | load (view index : Symbol)
  | store (view index value : Symbol)
  | call (target : String) (args : List Symbol)
  deriving DecidableEq

structure Meaning where
  actions : List Action
  result : Symbol
  deriving DecidableEq

def Meaning.prepend (a : Action) (body : Meaning) : Meaning :=
  ⟨a :: body.actions,body.result⟩

inductive Arithmetic where
  | add | sub | mul
  deriving DecidableEq

namespace Arithmetic

def op : Arithmetic → IR.Bin
  | .add => .add | .sub => .sub | .mul => .mul

/-- Addition and multiplication commute. Either literal fixes the
    greatest value the other operand may take. -/
def literalLimit (k : Arithmetic) (a b : Symbol) : Option (Symbol × UInt64) :=
  if k = .sub then none else
  match b,a with
  | .word n,input | input,.word n =>
    let top := UInt64.size - 1
    some (input,(if k = .add then top - n.toNat else top / max 1 n.toNat).toUInt64)
  | _,_ => none

/-- An ordered action sequence for one authored operator. The position
    returned refers to the low word, even when overflow checks follow it. -/
def stages (k : Arithmetic) (wrapping : Bool) (a b : Symbol) (t : Nat) : Meaning :=
  if wrapping then ⟨[.binary k.op a b], .value t 0⟩
  else match literalLimit k a b with
  | some (x,limit) =>
    if limit == (UInt64.size-1).toUInt64 then ⟨[.binary k.op a b], .value t 0⟩
    else ⟨[.test .le x (.word limit), .binary k.op a b], .value (t+1) 0⟩
  | none => match k with
    | .add => ⟨[.binary .add a b, .test .le a (.value t 0)], .value t 0⟩
    | .sub => ⟨[.test .le b a, .binary .sub a b], .value (t+1) 0⟩
    | .mul => ⟨[.binary .mulHi a b, .test .eq (.value t 0) (.word 0), .binary .mul a b], .value (t+2) 0⟩

end Arithmetic

namespace Expression

structure State where
  vars : Std.HashMap String Symbol
  actions : Array Action := #[]

abbrev Build := StateT State (Except String)

def name (n : String) : Build Symbol := do
  let some s := (← get).vars[n]? | throw s!"unknown expression input '{n}'"
  return s

/-- Append an action and return its output row. Row zero holds the inputs. -/
def push (a : Action) : Build Nat := do
  let t := (← get).actions.size + 1
  modify fun st => {st with actions := st.actions.push a}
  return t

def wrappedShift (op : IR.Bin) (a b : Symbol) : Build Symbol := do
  match a,b with
  | .word x,.word y => return .word (op.eval x y)
  | _,_ => return .value (← push (.binary op a b)) 0

def binary (wrapping : Bool) (token : String) (a b : Symbol) : Build Symbol := do
  if token == "/" || token == "%" then
    return .value (← push (.divide a b)) (if token == "/" then 0 else 1)
  let bitwise : Option IR.Bin := match token with
    | "&" => some .band | "|" => some .bor | "^" => some .xor
    | "<<" | "<<%" => some .shl | ">>" | ">>%" => some .shr
    | _ => none
  if let some op := bitwise then
    if !wrapping && (token == "<<" || token == ">>") then
      let small : Bool := match b with | .word count => count < 64 | _ => false
      unless small do discard <| push (.test .le b (.word 63))
      if token == "<<" then
        let top := UInt64.ofNat (2^64-1)
        let limit : Symbol ← match b with
          | .word n => pure (.word (IR.Bin.shr.eval top n))
          | _ => pure (.value (← push (.binary .shr (.word top) b)) 0)
        discard <| push (.test .le a limit)
    else if op matches .shl | .shr then return ← wrappedShift op a b
    return .value (← push (.binary op a b)) 0
  let (op,wrap) ← match token with
    | "+" => pure (Arithmetic.add, wrapping) | "+%" => pure (Arithmetic.add, true)
    | "-" => pure (Arithmetic.sub, wrapping) | "-%" => pure (Arithmetic.sub, true)
    | "*" => pure (Arithmetic.mul, wrapping) | "*%" => pure (Arithmetic.mul, true)
    | _ => throw s!"unsupported word operator '{token}'"
  let t := (← get).actions.size + 1
  let body := op.stages wrap a b t
  modify fun st => {st with actions := st.actions ++ body.actions.toArray}
  return body.result

def operationMeaning (token : String) (wrapping : Bool) (a b : Symbol) : Result Meaning := do
  let (answer,state) ← (binary wrapping token a b).run {vars := {}}
  return ⟨state.actions.toList,answer⟩

end Expression
end Vive.Compiler.Correspondence
