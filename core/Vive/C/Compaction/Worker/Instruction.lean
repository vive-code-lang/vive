-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Parser
import Vive.C.Compaction.Worker.State
import Vive.C.Objects.Worker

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
  deriving DecidableEq, Repr

inductive Instruction where
  | transfer (b : Block)
  | test (op : Operation) (yes no : String)
  | invoke (fn : String) (args : Operands) (yes no : String)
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
  let (src,ts) ← place ts
  return (.copy dst src,ts)

private def condition (ts : Tokens) : Option (Operation × Tokens) := do
  if let some rest := consume "vv_compact_slice_open(&" ts then
    let (dst,ts) ← place rest
    let (src,ts) ← place (← consume ", &" ts)
    let (start,ts) ← Scalar.Parser.expression {} (← consume "," ts)
    let (n,ts) ← Scalar.Parser.expression {} (← consume "," ts)
    let .name t :: ts ← consume ", sizeof(" ts | none
    return (.slice dst src start n t,← consume "))" ts)
  let (v,ts) ← place ts
  return (.zero v,← consume "== UINT64_C(0)" ts)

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
  let .name fn :: ts := ts | none
  let (a,ts) ← place (← consume "(&" ts)
  let (b,ts) ← place (← consume ", &" ts)
  let (yes,ts) ← jump (← consume "))" ts)
  let (no,ts) ← jump ts
  return (.invoke fn ⟨a,b⟩ yes no,ts)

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
    if let some rest := consume "if (" ts then return ← branch rest
    let (dst,ts) ← place ts
    let (op,ts) ← assign dst (← consume "=" ts)
    let (next,ts) ← jump (← consume ";" ts)
    return (.test op next next,ts)

def worker (source : String) : Option Worker :=
  Scalar.Parser.parseWorkerAs Objects.Parser.declarations instruction source

def Worker.formals (w : Worker) : Option Operands := do
  let [a,b] := w.params | none
  guard (a.pointer && b.pointer)
  return ⟨a.place,b.place⟩

end Vive.C.Compaction
