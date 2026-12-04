-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser

namespace Vive.Surface.Frame

/-- A literal actual needs no slot. A local binding borrows the same bytes. -/
def literalName (site : Site) (name : String) (dest : Option String) : Compile String := do
  let bytes := "\"" ++ name ++ "\""
  let some dst := dest | return bytes
  emit site ["bytes.window",dst,bytes,"0",toString name.utf8ByteSize,"?"]
  return dst

private def packedWords (values : Array Nat) : String := Id.run do
  let mut out := "\""
  for n in values do
    for i in [:8] do
      out := out ++ "\\x" ++ (n >>> (8*i)).toUInt8.toBitVec.toHex
  return out.push '"'

/-- Return the byte offset of the entry in the sorted word table. A
    contiguous vocabulary needs just one subtraction and a bounds test. -/
private def position (s : Site) (keys : Array Nat) (tag : String) : Compile String := do
  let pos ← freshWord
  if keys.back! - keys[0]! + 1 == keys.size then
    emit s ["sub",pos,tag,toString keys[0]!]
    emit s ["lt",pos,toString keys.size,"?"]
    emit s ["mul",pos,pos,"8"]
    return pos
  let lo ← freshWord
  let hi ← freshWord
  let mid ← freshWord
  let key ← freshWord
  let head ← freshLabel
  let found ← freshLabel
  let left ← freshLabel
  let test ← freshLabel
  emit s ["set",lo,"0"]
  emit s ["set",hi,toString keys.size]
  emit s [head ++ ":"]
  emit s ["lt",lo,hi,"?"]
  emit s ["sub",mid,hi,lo]
  emit s ["shr",mid,mid,"1"]
  emit s ["add",mid,lo,mid]
  emit s ["mul",pos,mid,"8"]
  emit s ["bytes.read",key,packedWords keys,pos,"u64le","?"]
  emit s ["eq",tag,key,"->",found,test]
  emit s [test ++ ":"]
  emit s ["lt",key,tag,"else",left]
  emit s ["add",lo,mid,"1"]
  emit s ["jump",head]
  emit s [left ++ ":"]
  emit s ["set",hi,mid]
  emit s ["jump",head]
  emit s [found ++ ":"]
  return pos

/-- Borrow the selected spelling from the usual immutable literal pool.
    The extra final offset gives the length of the last spelling. -/
def codeSpelling (site book : Token) (tag : String) (dest : Option String) : Compile String := do
  let some g := (← get).codes.group? book.text | problem book s!"unknown code family '{book.text}'"
  let s := site.toSite
  if let some n := tag.toNat? then
    let direct := g.members[n]?.filter (·.2 == n)
    if let some (name,_) := direct <|> g.members.find? (·.2 == n) then
      return ← literalName s name dest
  let dst ← if let some d := dest then pure d else freshSlot "bytes"
  let sorted := g.members.qsort (·.2 < ·.2)
  let pos ← position s (sorted.map Prod.snd) tag
  let mut labels := ""
  let mut offsets := #[0]
  for (name,_) in sorted do
    labels := labels ++ name
    offsets := offsets.push labels.utf8ByteSize
  let table := packedWords offsets
  let start ← freshWord
  let len ← freshWord
  emit s ["bytes.read",start,table,pos,"u64le","?"]
  emit s ["add",pos,pos,"8"]
  emit s ["bytes.read",len,table,pos,"u64le","?"]
  emit s ["sub",len,len,start]
  emit s ["bytes.window",dst,"\"" ++ labels ++ "\"",start,len,"?"]
  return dst

end Vive.Surface.Frame
