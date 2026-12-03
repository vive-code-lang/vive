-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Syntax
import Vive.C.Scalar.Header.Tokens

/-! Read a checked or unchecked cursor transfer from C tokens. Every
occurrence of the cursor, including the indexed lvalue and the operand
of a pre- or post-increment, must name the same object. -/
namespace Vive.C.Compaction
open Scalar (Tokens Place Expr)
open Scalar.Header (consume)

private def place (ts : Tokens) : Option (Place × Tokens) := do
  let (.load (.outer p),ts) ← Scalar.Parser.head (2*ts.length+1) {} ts | none
  return (p,ts)

private def expression := Scalar.Parser.expression {}

private inductive Index where
  | read | back | kept | last

private def index (c : Place) (ts : Tokens) : Option (Index × Tokens) := do
  if let .symbol "--" :: ts := ts then
    let (p,ts) ← place ts
    guard (p == .field (.field c "storage") "len")
    return (.back,ts)
  let (p,ts) ← place ts
  if p == .field c "read" then return (.read,←consume "++" ts)
  guard (p == .field c "kept")
  if let .symbol "++" :: ts := ts then return (.kept,ts)
  return (.last,←consume "- 1" ts)

private inductive LValue where
  | slot (p : Place)
  | cell (c : Place) (type_ : String) (idx : Index)

private def cell (ts : Tokens) : Option (LValue × Tokens) := do
  let .name type_ :: ts ← consume "((" ts | none
  let (.field (.field c "storage") "data",ts) ← place (←consume "*)" ts) | none
  let (i,ts) ← index c (←consume ")[" ts)
  return (.cell c type_ i,←consume "]" ts)

private def lvalue (ts : Tokens) : Option (LValue × Tokens) :=
  cell ts <|> (place ts).map fun (p,ts) => (.slot p,ts)

private def start (c : Place) (ts : Tokens) : Option (Transfer × Tokens) := do
  let (b,ts) ← place (←consume "(vv_compact){.storage =" ts)
  let (kept,ts) ← expression (←consume ", .kept =" ts)
  let (read,ts) ← expression (←consume ", .read =" ts)
  guard (kept == read)
  return (⟨.start kept,c,b⟩,←consume "};" ts)

private def stop (b : Place) (ts : Tokens) : Option (Transfer × Tokens) := do
  let (.field c "storage",ts) ← place ts | none
  let (p,ts) ← place (←consume ";" ts)
  guard (p == .field b "len")
  if let .symbol "=" :: ts := ts then
    let (k,ts) ← place ts
    guard (k == .field c "kept")
    return (⟨.stop true,c,b⟩,←consume ";" ts)
  let (r,ts) ← place (←consume "-=" ts)
  let (k,ts) ← place (←consume "-" ts)
  guard (r == .field c "read" && k == .field c "kept")
  return (⟨.stop false,c,b⟩,←consume ";" ts)

private def transfer (dst src : LValue) (copy : Option String) : Option Transfer := do
  let (c,p,type_,mk) ← match dst,src with
    | .slot p,.cell c t .read => some (c,p,t,Move.next)
    | .slot p,.cell c t .back => some (c,p,t,Move.nextBack)
    | .cell c t .kept,.slot p => some (c,p,t,Move.keep)
    | _,_ => none
  guard (copy.getD type_ == type_)
  return ⟨mk type_ copy.isSome,c,p⟩

def assignment (ts : Tokens) : Option (Transfer × Tokens) := do
  if let some rest := consume "memcpy(&(" ts then
    let (dst,ts) ← lvalue rest
    let (src,ts) ← lvalue (←consume "), &(" ts)
    let .name type_ :: ts ← consume "), sizeof(" ts | none
    return (←transfer dst src type_,←consume "));" ts)
  let (dst,ts) ← lvalue ts
  let ts ← consume "=" ts
  if let .slot p := dst then
    if let some start_ := start p ts then return start_
    if let some stop_ := stop p ts then return stop_
    if let .symbol "&" :: ts := ts then
      let (.cell c type_ .last,ts) ← cell ts | none
      return (⟨.last type_,c,p⟩,←consume ";" ts)
  let (src,ts) ← lvalue ts
  return (←transfer dst src none,←consume ";" ts)

private def jump : Tokens → Option (String × Tokens)
  | .name "goto" :: .name dst :: .symbol ";" :: rest => some (dst,rest)
  | _ => none

def readTransfer (ts : Tokens) : Option (Transfer × Option String × Tokens) := do
  if let some rest := consume "if (!(" ts then
    let (cond,ts) ← expression rest
    let (no,ts) ← jump (←consume "))" ts)
    let (body,ts) ← assignment ts
    guard (body.move.acceptsGuard true && cond == body.test)
    return (body,some no,ts)
  let (body,ts) ← assignment ts
  guard (body.move.acceptsGuard false)
  return (body,none,ts)

def parse (ts : Tokens) : Option Block := do
  let (body,no,ts) ← readTransfer ts
  let (yes,[]) ← jump ts | none
  return ⟨body,yes,no⟩

def read (text : String) := (Scalar.Lexer.tokenize text).bind parse

end Vive.C.Compaction
