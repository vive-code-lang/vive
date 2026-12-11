-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Surface.Frame.CodeNames.Data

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
  let mid ← freshWord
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
  emit s ["mul",pos,mid,toString pool.layout.bytes]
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

private def borrow (s : Site) (dst pos : String) (pool : BytePool) : Compile String := do
  let start ← freshWord
  let len ← freshWord
  emit s ["bytes.read",start,pool.offsets,pos,pool.layout.spelling,"?"]
  emit s ["add",pos,pos,toString pool.layout.bytes]
  emit s ["bytes.read",len,pool.offsets,pos,pool.layout.spelling,"?"]
  emit s ["sub",len,len,start]
  emit s ["bytes.window",dst,pool.payload,start,len,"?"]
  return dst

def byteCell (t : Token) (s : Site) (col : ByteColumn) (index : String) (dest : Option String) : Compile String := do
  if let some (bytes,size) := col.literal? index then
    return ← literalBytes s bytes size dest
  let pool ← match col.pool.get with
    | .ok pool => pure pool
    | .error msg => problem t msg
  let dst ← if let some d := dest then pure d else freshSlot "bytes"
  let pos ← freshWord
  emit s ["lt",index,toString pool.size,"?"]
  emit s ["mul",pos,index,toString pool.layout.bytes]
  borrow s dst pos pool

def findFamily (book : Token) : Compile CodeGroup := do
  let codes := (← get).codes
  let some g := codes.group? book.text | problem book (codes.unknownFamily book.text)
  return g

def memberValue (family : String) (group : CodeGroup) (key : Token) (mask := false) : Compile Nat :=
  match group.value family key.text mask with
  | .error msg => problem key msg
  | .ok n => pure n

/-- A member's assigned code is its bit position, even for sparse families.
    Dynamic members use ordinary word conditions and keep their written order. -/
def codeMask (site : Token) (args : Array Expr) : Compile Expr := do
  let some book := args[0]?.bind Expr.bareName? | problem site "maskof expects a code family"
  let group ← findFamily book
  let mut fixed := 0
  let mut choices := #[]
  if args.size == 1 then
    for (name,n) in group.members do
      match CodeGroup.bit book.text name n with
      | .error msg => problem book msg
      | .ok mask => fixed := fixed ||| mask
  else
    for arg in args[1:] do
      let (key,condition) ← match namedArgument? arg, arg.bareName? with
        | some (name,test), _ => pure (name, some test)
        | none, some key => pure (key, none)
        | _, _ => problem site "expected a member name in maskof"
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
  let pos ← freshWord
  match index with
  | .range first step =>
    emit s ["sub",pos,tag,toString first]
    if step != 1 then
      let rest ← freshWord
      emit s ["divmod",pos,rest,pos,toString step,"?"]
      emit s ["eq",rest,"0","?"]
    emit s ["lt",pos,toString pool.size,"?"]
    emit s ["mul",pos,pos,toString pool.layout.bytes]
  | .sorted keys => search s pool keys tag pos
  borrow s dst pos pool

end Vive.Surface.Frame
