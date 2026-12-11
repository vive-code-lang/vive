-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Integer
import Vive.Core.Native.Literals
import Vive.Core.TableCheck
import Vive.Core.TableDomain.Storage
import Vive.Core.TableReader

namespace Vive.Core.Native

/-- Only qualified C products wrap their fields in anonymous unions.
    An inline array has a single data member. Read the integral leaves
    in the same order as the reference value. -/
private partial def rowLiteral (labels : C.Objects.Labels) (shape : IntegralShape) (words : Array UInt64) (start : Nat) :
    String × Nat := Id.run do
  let mut fields := []
  let mut next := start
  match shape with
  | .scalar rep =>
    let n := rep.decode words[start]!
    let text := if -2147483647 ≤ n && n ≤ 2147483647 then toString n else Integer.constant n
    return (text, start+1)
  | .product record items =>
    if items.isEmpty then return ("{0}",next)
    let wrap := record.reprC && labels.names.isEmpty
    for (item,i) in items.zipIdx do
      let (cell,stop) := rowLiteral (labels.child i) item words next
      fields := (if wrap then "{" ++ cell ++ "}" else cell) :: fields
      next := stop
    return ("{" ++ String.intercalate "," fields.reverse ++ "}", next)
  | .array size elem =>
    for _ in [:size] do
      let (cell,stop) := rowLiteral labels.element elem words next
      fields := cell :: fields
      next := stop
    return ("{{" ++ String.intercalate "," fields.reverse ++ "}}", next)

private def rows (layout : Layout) (records : List Record) (ty : Ty)
    (symbol : String) (words : Array UInt64) (count : Nat) : Result String := do
  let some shape := IntegralShape.ofType? records ty | throw "expected integral table result"
  let labels := layout.labels ty
  let mut items := []
  let mut start := 0
  for _ in [:count] do
    let (text,next) := rowLiteral labels shape words start
    items := text :: items
    start := next
  let objects := String.intercalate ",\n" items.reverse
  return "const " ++ layout.ctype ty ++ " " ++ symbol ++ "[] = {\n" ++ objects ++ "\n};"

def RowImage.declaration (image : RowImage) (name ctype : String) :=
  "#ifdef __cplusplus\nextern \"C\"\n#else\nextern\n#endif\nconst " ++ ctype ++ " " ++ image.symbol name ++ "[];"

def RowImage.ctype (image : RowImage) (layout : Layout) (proc : Proc) :=
  match image.width? with
  | some width => s!"uint{width.bits}_t"
  | none => layout.ctype proc.args[1]!.ty

def RowImage.definition (image : RowImage) (m : Module) (proc : Proc) (tableWords : TableReader) : Result String := do
  let some spec := proc.tabulate | throw "missing table initializer"
  let name := proc.name
  let cells ← tableWords name spec
  let symbol := image.symbol name
  let data ← match image.width? with
    | some width => pure (tableDeclaration cells width (some symbol))
    | none => rows m.layout m.graph.records proc.args[1]!.ty symbol cells image.count
  return if image.internal then "static " ++ data else image.declaration name (image.ctype m.layout proc) ++ "\n" ++ data

def RowImage.target (image : RowImage) (e : Emitter) :=
  if image.width?.isSome then e.place 0 else "(*" ++ e.formal 1 ++ ")"

def Emitter.tablePrefix (e : Emitter) (target symbol : String) (count : Nat) (complete := false) :=
  let ty := e.proc.decl.args[0]!.ty
  let ordinal := e.place 0
  let hit := target ++ " = " ++ symbol ++ "[" ++ ordinal ++ "]; return true;"
  if TableDomain.coversStorage ty count then "  " ++ hit else
    -- A negative signed ordinal must reach the original checked body.
    let key := if ty.intDomain?.any (·.rep.signed) then "(uint64_t)" ++ ordinal else ordinal
    let miss := if complete then "\n  return false;" else ""
    "  if (" ++ key ++ " < UINT64_C(" ++ toString count ++ ")) { " ++ hit ++ " }" ++ miss

def Emitter.tabulation (e : Emitter) (tableWords : TableReader) : Result (List String) := do
  if e.debugInfo.any (·.stepping) then return []
  let some spec := e.proc.decl.tabulate | return []
  let name := e.proc.decl.name
  let target := "(*" ++ e.formal 1 ++ ")"
  if let some image := e.rowImage? name then
    return [e.tablePrefix (image.target e) (image.symbol name) image.count]
  let words ← tableWords name spec
  let (decl,target) ← match spec.width with
    | some width => pure (tableDeclaration words width,e.place 0)
    | none => do
      let decl ← rows e.layout e.graph.records e.proc.decl.args[1]!.ty "table" words spec.count
      pure ("static " ++ decl, target)
  return ["  " ++ decl, e.tablePrefix target "table" spec.count]

end Vive.Core.Native
