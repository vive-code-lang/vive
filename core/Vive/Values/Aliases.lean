import Vive.Values.IR
import Vive.SourceSlots

namespace Vive.Values

structure Alias where
  name : String
  param : String
  rhs : String
  location : String
  deriving Repr, Inhabited

private inductive TypeExpr where
  | atom (name : String)
  | app (name : String) (arg : TypeExpr)
  deriving Inhabited

private def parseExpr : Nat → String → Result TypeExpr
  | 0, _ => throw "invalid type expression"
  | fuel + 1, s => do
    let head := s.takeWhile (· != '<')
    let name ← SourceSlots.identifier head
    if head == s then return .atom name
    unless s.endsWith ">" do throw s!"expected '>' in type '{s}'"
    let arg := (s.drop (head.length + 1)).dropRight 1
    return .app name (← parseExpr fuel arg)

private def expr (s : String) := parseExpr (s.length + 1) s

def parseAlias (location : String) (words : List String) : Result Alias := do
  let ["type", lhs, "=", rhs] := words | throw s!"{location}: expected 'type Name<T> = Type'"
  let .app name (.atom param) ← expr lhs | throw s!"{location}: expected one alias parameter"
  if ["word", "owner", "buffer"].contains name then throw s!"{location}: reserved type name '{name}'"
  if ["word", "owner", "buffer"].contains param then throw s!"{location}: reserved type name '{param}'"
  discard <| expr rhs
  return ⟨name, param, rhs, location⟩

/-- Resolve each argument in its caller's scope before substituting it, even
    when the alias does not use its parameter. An alias body sees only its
    own parameter and the program's declared types. -/
private partial def resolve (aliases : List Alias) (records path : List String)
    (bound : Option (String × Ty)) : TypeExpr → Result Ty
  | .atom n => do
    if let some (name, a) := bound then
      if name == n then return a
    if n == "word" then return .word
    if n == "owner" then return .owner
    if n == "buffer" then throw "expected buffer<type>"
    if aliases.any (·.name == n) then throw s!"alias '{n}' requires a type argument"
    if records.contains n then return .named n
    throw s!"unknown record '{n}'"
  | .app n a => do
    let arg ← resolve aliases records path bound a
    if n == "buffer" then return .buf arg
    let some decl := aliases.find? (·.name == n) | throw s!"unknown type constructor '{n}'"
    if path.contains n then throw s!"{decl.location}: cyclic type alias '{n}'"
    resolve aliases records (n :: path) (some (decl.param, arg)) (← expr decl.rhs)

def resolveType (aliases : List Alias) (records : List String) (param : Option String) (source : String) : Result Ty := do
  resolve aliases records [] (param.map (fun n => (n, .var n))) (← expr source)

def validateAliases (aliases : List Alias) (records : List String) : Result Unit := do
  let mut seen := []
  for a in aliases do
    if seen.contains a.name then throw s!"{a.location}: duplicate type alias '{a.name}'"
    if records.contains a.name then throw s!"{a.location}: '{a.name}' names both a record and an alias"
    seen := a.name :: seen
  for a in aliases do
    let rhs ← expr a.rhs
    let r := resolve aliases records [a.name] (some (a.param, .var a.param)) rhs
    discard <| r.mapError (fun msg => if msg.startsWith (a.location ++ ":") then msg else s!"{a.location}: {msg}")

end Vive.Values
