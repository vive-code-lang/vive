-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Parser
import Vive.C.Compaction.Worker.Arguments

/-! Read the enclosing C worker, including moves through record
fields, queries, releases and calls by address. -/
namespace Vive.C.Compaction
open Scalar (Tokens Place Expr)
open Scalar.Header (consume)

inductive Operation where
  | copy (dst src : Place)
  | borrow (dst src : Place)
  | measure (dst src : Place)
  | slice (dst src : Place) (start count : Expr) (element : String)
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

private def assign (dst : Place) (ts : Tokens) : Option (Operation × Tokens) := do
  if let .symbol "&" :: rest := ts then
    let (src,tail) ← place rest
    return (.borrow dst src,tail)
  if let some rest := consume "vv_compact_unread(&" ts then
    let (src,tail) ← place rest
    return (.measure dst src,← consume ")" tail)
  match ← Scalar.Parser.expression {} ts with
  | (.binary op a b,ts) => return (.binary dst op a b,ts)
  | (.load (.outer (.field src "len")),ts) => return (.len dst src,ts)
  | (.load (.outer src),ts) => return (.copy dst src,ts)
  | _ => none

private def condition (ts : Tokens) : Option (Operation × Tokens) := do
  if let some rest := consume "vv_compact_slice_open(&" ts then
    let (dst,ts) ← place rest
    let (src,ts) ← place (← consume ", &" ts)
    let (start,ts) ← Scalar.Parser.expression {} (← consume "," ts)
    let (n,ts) ← Scalar.Parser.expression {} (← consume "," ts)
    let .name t :: ts ← consume ", sizeof(" ts | none
    return (.slice dst src start n t,← consume "))" ts)
  let (.binary op a b,ts) ← Scalar.Parser.expression {} ts | none
  match op,a,b with
  | .eq,.load (.outer v),.literal .u64 0 => return (.zero v,ts)
  | _,_,_ => return (.compare op a b,ts)

private def free (ts : Tokens) : Option (Instruction × Tokens) := do
  let (.field buf "len",ts) ← place (← consume "if (!(" ts) | none
  let (no,ts) ← jump (← consume "== 0))" ts)
  let (p,ts) ← place (← consume "vv_buffer_free(&" ts)
  guard (buf == p)
  let (yes,ts) ← jump (← consume ");" ts)
  return (.test (.release buf) yes no,ts)

private def branch (ts : Tokens) : Option (Instruction × Tokens) := do
  if let some (op,ts) := condition ts then
    let (yes,ts) ← jump (← consume ")" ts)
    let (no,ts) ← jump ts
    return (.test op yes no,ts)
  let (call,tail) ← Scalar.Parser.invocation (.name "if" :: .symbol "(" :: ts)
  let out := match call.args with
    | [⟨a,true⟩,⟨b,true⟩] => Instruction.invoke call.symbol ⟨a,b⟩ call.yes call.no
    | args => .apply_ call.symbol (args.map (⟨·,0⟩)) call.yes call.no
  return (out,tail)

private def instruction (ts : Tokens) : Option (Instruction × Tokens) := do
  match ts with
  | .name "return" :: .name "true" :: .symbol ";" :: tail => return (.ret true,tail)
  | .name "return" :: .name "false" :: .symbol ";" :: tail => return (.ret false,tail)
  | .name "goto" :: .name dst :: .symbol ";" :: tail => return (.jump dst,tail)
  | ts =>
    if let some (body,no,rest) := readTransfer ts then
      let (dst,tail) ← jump rest
      return (.transfer ⟨body,dst,no⟩,tail)
    if let some ins := free ts then return ins
    if let some (swap,yes,no,rest) := Rearrange.readSwap ts then return (.test (.swap swap) yes no,rest)
    if let some rest := consume "if (" ts then return ← branch rest
    if let some (name,[⟨src,true⟩],tail) := Scalar.Parser.callHead ts then
      let (dst,rest) ← jump (← consume ";" tail)
      return (.test (.destroy name src) dst dst,rest)
    let (dst,ts) ← place ts
    let (op,ts) ← assign dst (← consume "=" ts)
    let (next,ts) ← jump (← consume ";" ts)
    return (.test op next next,ts)

def worker (source : String) : Option Worker :=
  Scalar.Parser.parseWorkerAs Objects.Parser.declarations instruction source

def Worker.formals (w : Worker) : Option Operands := pairFormals w.params

end Vive.C.Compaction
