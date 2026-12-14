-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Syntax
import Vive.C.Reader

/-! Read a checked or unchecked cursor transfer from C tokens. Every
occurrence of the cursor, including the indexed lvalue and the operand
of a pre- or post-increment, must name the same object. -/
namespace Vive.C.Compaction
open Scalar (Tokens Place Expr)
open Read (load after arg skip accept equal)

private inductive Index where
  | read | back | kept | last

private def index (c : Place) : Read Index := do
  if ← accept "--" then
    equal load (.field (.field c "storage") "len")
    return .back
  let p ← load
  if p == .field c "read" then
    skip "++"
    return .read
  guard (p == .field c "kept")
  if ← accept "++" then return .kept
  skip "- 1"
  return .last

private inductive LValue where
  | slot (p : Place)
  | cell (c : Place) (type_ : String) (idx : Index)

private def cell : Read LValue := do
  let type_ ← after "((" Read.named
  let .field (.field c "storage") "data" ← after "*)" load | failure
  let i ← after ")[" (index c)
  skip "]"
  return .cell c type_ i

private def lvalue : Read LValue := cell <|> LValue.slot <$> load

private def start (c : Place) : Read Transfer := do
  let b ← after "(vv_compact){.storage =" load
  let kept ← arg ", .kept ="
  Read.expect ", .read =" kept
  skip "};"
  return ⟨.start kept,c,b⟩

private def stop (b : Place) : Read Transfer := do
  let .field c "storage" ← load | failure
  equal (after ";" load) (.field b "len")
  let finish ← accept "="
  unless finish do
    equal (after "-=" load) (.field c "read")
    skip "-"
  equal load (.field c "kept")
  skip ";"
  return ⟨.stop finish,c,b⟩

private def transfer (dst src : LValue) (copy : Option String) : Option Transfer := do
  let (c,p,type_,mk) ← match dst,src with
    | .slot p,.cell c t .read => some (c,p,t,Move.next)
    | .slot p,.cell c t .back => some (c,p,t,Move.nextBack)
    | .cell c t .kept,.slot p => some (c,p,t,Move.keep)
    | _,_ => none
  guard (copy.getD type_ == type_)
  return ⟨mk type_ copy.isSome,c,p⟩

def assignment : Read Transfer := do
  if ← accept "memcpy(&(" then
    let dst ← lvalue
    let src ← after "), &(" lvalue
    let type_ ← after "), sizeof(" Read.named
    skip "));"
    liftM (transfer dst src type_)
  else
    let dst ← lvalue
    skip "="
    let src ← match dst with
      | .cell .. => LValue.slot <$> load
      | .slot p => do
        if ← accept "&" then
          let .cell c type_ .last ← cell | failure
          skip ";"
          return ⟨.last type_,c,p⟩
        let some src ← optional cell | return ← start p <|> stop p
        pure src
    skip ";"
    liftM (transfer dst src none)

def jump : Tokens → Option (String × Tokens)
  | .name "goto" :: .name dst :: .symbol ";" :: rest => some (dst,rest)
  | _ => none

def readTransfer : Read (Transfer × Option String) := do
  if ← accept "if (!(" then
    let cond ← Scalar.Parser.expression {}
    let no ← after "))" jump
    let body ← assignment
    guard (body.move.acceptsGuard true && cond == body.test)
    return (body,some no)
  let body ← assignment
  guard (body.move.acceptsGuard false)
  return (body,none)

def parse : Tokens → Option Block := Read.complete do
  let (body,no) ← readTransfer
  return ⟨body,← jump,no⟩

def read (text : String) := (Scalar.Lexer.tokenize text).bind parse

end Vive.C.Compaction
