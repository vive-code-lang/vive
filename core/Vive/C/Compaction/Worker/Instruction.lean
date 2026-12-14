-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Parser
import Vive.C.Compaction.Worker.Arguments

/-! Read the enclosing C worker, including moves through record
fields, queries, releases and calls by address. -/
namespace Vive.C.Compaction
open Scalar (Tokens Place Expr)
open Read (skip after load accept equal)

inductive Operation where
  | copy (dst src : Place)
  | borrow (dst src : Place)
  | measure (dst src : Place)
  | whole (dst src : Place) (element : String)
  | zero (word : Place)
  | release (buf : Place)
  | len (dst buf : Place)
  | binary (dst : Place) (op : Scalar.Binary) (a b : Expr)
  | compare (op : Scalar.Binary) (a b : Expr)
  | swap (op : Rearrange.Swap)
  | destroy (name : String) (value : Place)
  deriving DecidableEq, Repr

inductive Instruction where
  | transfer (b : Block)
  | test (op : Operation) (yes no : String)
  | invoke (fn : String) (args : Operands) (yes no : String)
  | apply_ (fn : String) (args : List Argument) (yes no : String)
  | jump (label : String)
  | ret (ok : Bool)
  deriving DecidableEq, Repr

abbrev Worker := Scalar.Worker Instruction Objects.Variable

private def assign (dst : Place) : Read Operation := do
  if ← accept "&" then return .borrow dst (← load)
  if ← accept "vv_compact_unread(&" then return .measure dst (← load <* skip ")")
  if ← accept "VV_LITERAL(vv_slice){" then
    let (src,.unread ty) ← Objects.Parser.resident | failure
    skip "}"
    return .whole dst src ty
  match ← Scalar.Parser.expression {} with
  | .binary op a b => return .binary dst op a b
  | .load (.outer (.field src "len")) => return .len dst src
  | .load (.outer src) => return .copy dst src
  | _ => failure

private def condition : Read Operation := do
  let .binary op a b ← Read.arg "if (" | failure
  match op,a,b with
  | .eq,.load (.outer v),.literal .u64 0 => return .zero v
  | _,_,_ => return .compare op a b

private def free : Read Instruction := do
  let .field buf "len" ← after "if (!(" load | failure
  let no ← after "== 0))" jump
  equal (after "vv_buffer_free(&" load) buf
  return .test (.release buf) (← after ");" jump) no

private def branch : Read Instruction := do
  if let some op ← optional condition then return .test op (← after ")" jump) (← jump)
  let call ← Scalar.Parser.invocation
  match call.args with
  | [⟨a,true⟩,⟨b,true⟩] => return .invoke call.symbol ⟨a,b⟩ call.yes call.no
  | args => return .apply_ call.symbol (args.map (⟨·,0⟩)) call.yes call.no

private def operation : Read Operation := do
  if let some (name,[⟨src,true⟩],rest) := Scalar.Parser.callHead (← get) then
    set rest
    return .destroy name src
  let dst ← load
  after "=" (assign dst)

private def instruction (ts : Tokens) : Option (Instruction × Tokens) := do
  match ts with
  | .name "return" :: .name "true" :: .symbol ";" :: tail => return (.ret true,tail)
  | .name "return" :: .name "false" :: .symbol ";" :: tail => return (.ret false,tail)
  | .name "goto" :: .name dst :: .symbol ";" :: tail => return (.jump dst,tail)
  | ts =>
    if let some ((body,no),rest) := readTransfer ts then
      let (dst,tail) ← jump rest
      return (.transfer ⟨body,dst,no⟩,tail)
    if let some ins := free ts then return ins
    if let some (swap,yes,no,rest) := Rearrange.readSwap ts then return (.test (.swap swap) yes no,rest)
    if let .name "if" :: .symbol "(" :: _ := ts then return ← branch ts
    let (op,rest) ← operation ts
    let (next,tail) ← after ";" jump rest
    return (.test op next next,tail)

def worker (source : String) : Option Worker :=
  Scalar.Parser.parseWorkerAs Objects.Parser.declarations instruction source

def Worker.formals (w : Worker) : Option Operands := pairFormals w.params

end Vive.C.Compaction
