-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.WordOps
import Vive.Surface.Frame.CodeNames.Data

/-! Read the actions for a spelling or an indexed byte column. The literal
    data come from the lexical vocabulary. Each bounds test, read, branch and
    window enters the ordinary script with its own continuation. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Expr)
open Surface.Frame (BytePool)

def indexedTable? (base : Expr) : Read (Option Surface.Frame.TableRead) := do
  let some (root,field) := Surface.Frame.tableBase? base | return none
  let ctx ← read
  let place ← ctx.calls.shadowsCatalog nameType base
  let env := ctx.source.environment
  let columns := (← get).columns
  let known := fun key => env.tables[key]? <|> columns[key]?
  let some item ← liftM (ctx.calls.indexedTable? env.codes known root field place) | return none
  if let some key := item.cache? then
    modify fun s => {s with columns := s.columns.insert key item.kind}
  return some item

private def windowAt (s : Site) (pool : BytePool) (dst pos : String) : Read String := do
  let start ← temporary
  let count ← temporary
  effect s "bytes.read" [start,pool.offsets,pos,pool.layout.spelling] .propagate
  effect s "add" [count,pos,toString pool.layout.bytes]
  effect s "bytes.read" [count,pool.offsets,count,pool.layout.spelling] .propagate
  effect s "sub" [count,count,start]
  effect s "bytes.window" [dst,pool.payload,start,count] .propagate
  return dst

private def literalBytes (s : Site) (bytes : String) (size : Nat) (target : Option String) : Read String := do
  let some dst := target | return bytes
  effect s "bytes.window" [dst,bytes,"0",toString size] .propagate
  return dst

private def ranged (s : Site) (pool : BytePool) (dst tag : String) (first step : Nat) : Read String := do
  let width := pool.layout.bytes
  let pos ← if first == 0 && step == 1 && width == 1 then pure tag else temporary
  if first != 0 then effect s "sub" [pos,tag,toString first]
  let distance := if first == 0 then tag else pos
  if step != 1 then
    let rest ← temporary
    effect s "divmod" [pos,rest,distance,toString step] .propagate
    effect s "eq" [rest,"0"] .propagate
  let row := if step == 1 then distance else pos
  effect s "lt" [row,toString pool.size] .propagate
  if width != 1 then effect s "mul" [pos,row,toString width]
  windowAt s pool dst pos

def indexedBytes (s : Site) (col : Surface.Frame.ByteColumn) (i : String) (target : Option String) : Read String := do
  if let some (bytes,size) := col.literal? i then
    return ← literalBytes s bytes size target
  let pool ← liftM col.pool.get
  let dst ← result target "bytes"
  ranged s pool dst i 0 1

private def namedLiteral (s : Site) (text : String) (target : Option String) : Read String :=
  literalBytes s ("\"" ++ text ++ "\"") text.utf8ByteSize target

def fieldName (site : Site) (arg : Expr) (target : Option String) : Read String := do
  let some (root :: fields) := components arg | throw "expected a record place"
  let some last := fields.getLast? | throw "expected a field"
  let s ← get
  let some ty := s.types[s.scope.names.place root]? | throw "missing record type"
  discard <| liftM ((← read).source.environment.shapes.project ty fields)
  namedLiteral site last target

private def search (s : Site) (pool : BytePool) (keys tag pos : String) : Read Unit := do
  let lo ← temporary
  let hi ← temporary
  let width := pool.layout.bytes
  let mid ← if width == 1 then pure pos else temporary
  let key ← temporary
  let loop_ ← label
  let hit ← label
  let smaller ← label
  let compare ← label
  effect s "set" [lo,"0"]
  effect s "set" [hi,toString pool.size]
  mark s loop_
  effect s "lt" [lo,hi] .propagate
  effect s "sub" [mid,hi,lo]
  effect s "shr" [mid,mid,"1"]
  effect s "add" [mid,lo,mid]
  if width != 1 then effect s "mul" [pos,mid,toString width]
  effect s "bytes.read" [key,keys,pos,pool.layout.spelling] .propagate
  effect s "eq" [tag,key] (.branch hit compare)
  mark s compare
  effect s "lt" [key,tag] (.otherwise smaller)
  effect s "add" [lo,mid,"1"]
  goto s loop_
  mark s smaller
  effect s "set" [hi,mid]
  goto s loop_
  mark s hit

def codeName (s : Site) (book : Surface.Token) (tag : String) (target : Option String) : Read String := do
  let some g := (← read).source.environment.codes.groupAt? book | throw "unknown code family"
  if let some text := g.spelling? tag then return ← namedLiteral s text target
  let (index,pool) := g.spellings
  let dst ← result target "bytes"
  match index with
  | .range first step => ranged s pool dst tag first step
  | .sorted keys =>
    let pos ← temporary
    search s pool keys tag pos
    windowAt s pool dst pos

end Vive.Compiler.Correspondence.Framed
