-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Surface.Frame.CodeNames.Data
import Vive.Surface.Frame.CodeNames.Mask

namespace Vive.Surface.Frame

/-- A literal actual needs no slot. A local binding borrows the same bytes. -/
private def literalBytes (site : Site) (bytes : String) (size : Nat) (dest : Option String) : Compile String := do
  let some dst := dest | return bytes
  emit site ["bytes.window",dst,bytes,"0",toString size,"?"]
  return dst

def literalName (site : Site) (name : String) (dest : Option String) : Compile String :=
  literalBytes site ("\"" ++ name ++ "\"") name.utf8ByteSize dest

/-- Find a sparse tag at the same byte offset as its spelling entry. -/
private def search (s : Site) (pool : BytePool) (keys tag pos : String) : Compile Unit := do
  let lo ← freshWord
  let hi ← freshWord
  let width := pool.layout.bytes
  let mid ← if width == 1 then pure pos else freshWord
  let key ← freshWord
  let head ← freshLabel
  let found ← freshLabel
  let left ← freshLabel
  let test ← freshLabel
  emit s ["set",lo,"0"]
  emit s ["set",hi,toString pool.size]
  emit s [head ++ ":"]
  emit s ["lt",lo,hi,"?"]
  emit s ["sub",mid,hi,lo]
  emit s ["shr",mid,mid,"1"]
  emit s ["add",mid,lo,mid]
  if width != 1 then emit s ["mul",pos,mid,toString width]
  emit s ["bytes.read",key,keys,pos,pool.layout.spelling,"?"]
  emit s ["eq",tag,key,"->",found,test]
  emit s [test ++ ":"]
  emit s ["lt",key,tag,"else",left]
  emit s ["add",lo,mid,"1"]
  emit s ["jump",head]
  emit s [left ++ ":"]
  emit s ["set",hi,mid]
  emit s ["jump",head]
  emit s [found ++ ":"]

/-- The position may be a caller's word. Read the second endpoint
    through the length slot so the position stays intact. -/
private def borrow (s : Site) (dst pos : String) (pool : BytePool) : Compile String := do
  let start ← freshWord
  let len ← freshWord
  emit s ["bytes.read",start,pool.offsets,pos,pool.layout.spelling,"?"]
  emit s ["add",len,pos,toString pool.layout.bytes]
  emit s ["bytes.read",len,pool.offsets,len,pool.layout.spelling,"?"]
  emit s ["sub",len,len,start]
  emit s ["bytes.window",dst,pool.payload,start,len,"?"]
  return dst

/-- A byte column is a dense, zero-based range of rows. Allocate a
    position only when a tag needs rebasing, division or scaling. -/
private def ranged (s : Site) (pool : BytePool) (dst tag : String) (first step : Nat) : Compile String := do
  let width := pool.layout.bytes
  let pos ← if first == 0 && step == 1 && width == 1 then pure tag else freshWord
  let mut i := tag
  if first != 0 then
    emit s ["sub",pos,i,toString first]
    i := pos
  if step != 1 then
    let rest ← freshWord
    emit s ["divmod",pos,rest,i,toString step,"?"]
    emit s ["eq",rest,"0","?"]
    i := pos
  emit s ["lt",i,toString pool.size,"?"]
  if width != 1 then emit s ["mul",pos,i,toString width]
  borrow s dst pos pool

def byteCell (t : Token) (s : Site) (col : ByteColumn) (index : String) (dest : Option String) : Compile String := do
  if let some (bytes,size) := col.literal? index then
    return ← literalBytes s bytes size dest
  let pool ← match col.pool.get with
    | .ok pool => pure pool
    | .error msg => problem t msg
  let dst ← if let some d := dest then pure d else freshSlot "bytes"
  ranged s pool dst index 0 1

def findFamily (book : Token) : Compile CodeGroup := do
  let codes := (← get).codes
  let some g := codes.groupAt? book | problem book (Codes.unknownFamily book.text)
  return g

def memberValue (family : String) (group : CodeGroup) (key : Token) (mask := false) : Compile Nat :=
  match group.value family key.text mask with
  | .error msg => problem key msg
  | .ok n => pure n

/-- A member's assigned code is its bit position, even for sparse families.
    Dynamic members use ordinary word conditions and keep their written order. -/
def codeMask (site : Token) (args : Array Expr) : Compile Expr := do
  let some book := args[0]?.bind catalogName? | problem site "maskof expects a code family"
  let group ← findFamily book
  let mut fixed := 0
  let mut choices := #[]
  if args.size == 1 then
    match CodeMask.whole group book.text with
    | .error msg => problem book msg
    | .ok mask => fixed := mask
  else
    for arg in args[1:] do
      let some (key,condition) := CodeMask.member? arg | problem site "expected a member name in maskof"
      let mask ← memberValue book.text group key true
      if let some test := condition then
        choices := choices.push (Expr.call {key with text := "if word"}
          #[test, .literalAt key.toSite mask, .literalAt key.toSite 0])
      else fixed := fixed ||| mask
  let mut result := Expr.literalAt site.toSite fixed
  for choice in choices do
    result := if result matches .literal _ 0 then choice
              else .binary {site with text := "|"} result choice
  return result

/-- Borrow the selected spelling from the usual immutable literal pool.
    The extra final offset gives the length of the last spelling. -/
def codeSpelling (site book : Token) (tag : String) (dest : Option String) : Compile String := do
  let g ← findFamily book
  let s := site.toSite
  if let some name := g.spelling? tag then return ← literalName s name dest
  let dst ← if let some d := dest then pure d else freshSlot "bytes"
  let (index,pool) := g.spellings
  match index with
  | .range first step => ranged s pool dst tag first step
  | .sorted keys =>
    let pos ← freshWord
    search s pool keys tag pos
    borrow s dst pos pool

end Vive.Surface.Frame
