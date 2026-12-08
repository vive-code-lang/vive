-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Surface.Frame.CodeColumns

namespace Vive.Surface.Frame

/-- A literal actual needs no slot. A local binding borrows the same bytes. -/
private def literalBytes (site : Site) (bytes : String) (size : Nat) (dest : Option String) : Compile String := do
  let some dst := dest | return bytes
  emit site ["bytes.window",dst,bytes,"0",toString size,"?"]
  return dst

def literalName (site : Site) (name : String) (dest : Option String) : Compile String :=
  literalBytes site ("\"" ++ name ++ "\"") name.utf8ByteSize dest

def packedWords (values : Array Nat) (width := 8) : String := Id.run do
  let mut out := "\""
  for n in values do
    for i in [:width] do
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

private def borrow (s : Site) (dst pos : String) (pool : BytePool) : Compile String := do
  let start ← freshWord
  let len ← freshWord
  emit s ["bytes.read",start,pool.offsets,pos,pool.layout.spelling,"?"]
  emit s ["add",pos,pos,toString pool.layout.bytes]
  emit s ["bytes.read",len,pool.offsets,pos,pool.layout.spelling,"?"]
  emit s ["sub",len,len,start]
  emit s ["bytes.window",dst,pool.payload,start,len,"?"]
  return dst

private def bytePool (rows : Array Source.Line) (cell : Source.Line → Except String String) :
    Except String BytePool := do
  let mut hex := ""
  let mut offsets := #[0]
  for i in [1:rows.size] do
    let bytes ← cell rows[i]!
    hex := hex ++ bytes
    offsets := offsets.push (hex.utf8ByteSize / 2)
  let stop := offsets.back!
  let layout : Core.ByteLayout :=
    if stop < 2^8 then .u8 else if stop < 2^16 then .u16le else if stop < 2^32 then .u32le else .u64le
  return ⟨rows.size-1,layout,packedWords offsets layout.bytes,CodeColumns.byteToken hex⟩

/-- The first row is the schema. Source and archived rows supply the same hex
    bytes for a literal read and for the shared runtime pool. -/
private def byteColumn (attrs : CodeGroup.Attributes) (col : CodeColumns.Column) (j : Nat) : ByteColumn :=
  let rows := attrs.declaration.body
  let cell (row : Source.Line) : Except String String := do
    let some raw := row.words[j+1]? | row.problem s!"missing column '{col.name}'"
    match attrs with
    | .compiled _ => pure raw
    | .source .. => CodeColumns.cell {} row col raw
  let literal? (index : String) := do
    let i ← index.toNat?
    let row ← rows[i+1]?
    let hex ← (cell row).toOption
    return (CodeColumns.byteToken hex, hex.utf8ByteSize / 2)
  ⟨literal?, Thunk.mk fun _ => bytePool rows cell⟩

/-- Resolve a column through the same imports as its vocabulary. A numeric
    table takes precedence over byte columns at any split of the name. -/
def Codes.column? (codes : Codes) (name : String) : Except String (Option TableKind) := do
  let mut family := ""
  let mut byteColumns := []
  for c in name.toList do
    if c == '_' then
      if let some attrs := (codes.group? family).bind (·.attributes) then
        let .ok fields := CodeColumns.columns attrs.declaration id
          | throw s!"invalid columns in '{family}'"
        for (col,j) in fields.zipIdx do
          if col.name == name then
            if let some (_,kind) := col.numericTable? then return some kind
            byteColumns := byteColumn attrs col j :: byteColumns
    family := family.push c
  match byteColumns with
  | [] => return none
  | [col] => return some (.bytes col)
  | _ => throw s!"ambiguous byte column '{name}'"

def column? (t : Token) : Compile (Option TableKind) := do
  match (← get).codes.column? t.text with
  | .error msg => problem t msg
  | .ok none => return none
  | .ok (some kind) =>
    modify fun s => {s with tables := s.tables.insert t.text kind}
    return some kind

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

def CodeGroup.spellings (g : CodeGroup) : Array Nat × BytePool := Id.run do
  let sorted := g.members.qsort (·.2 < ·.2)
  let mut labels := ""
  let mut offsets := #[0]
  for (name,_) in sorted do
    labels := labels ++ name
    offsets := offsets.push labels.utf8ByteSize
  let table := packedWords offsets
  return (sorted.map Prod.snd,⟨sorted.size,.u64le,table,"\"" ++ labels ++ "\""⟩)

def findFamily (book : Token) : Compile CodeGroup := do
  let some g := (← get).codes.group? book.text | problem book s!"unknown code family '{book.text}'"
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
  let (keys,pool) := g.spellings
  let pos ← position s keys tag
  borrow s dst pos pool

end Vive.Surface.Frame
