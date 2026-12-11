-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Source.Targets
import Vive.Surface.Intrinsic
import Vive.Surface.Lanes
import Vive.Surface.ModuleGraph
import Vive.Source.Visibility
import Vive.Surface.Resolve.Rewrite

namespace Vive.Surface
namespace Resolve

structure Scope where
  unit : UnitSource
  imports : Std.HashMap String String
  declarations : Std.HashMap String Decl
  deriving Inhabited

structure Names where
  root : String
  modules : Std.HashMap String Scope := {}
  tags : Std.HashSet String := {"Ok","Err"}
  -- The direct single-file profile exposes its authored local type spellings. A
  -- linked declaration instead carries its nominal identity across module boundaries.
  qualifiedTypes : Bool := false
  deriving Inhabited

def Names.collect (g : ModuleGraph) : Names := Id.run do
  let mut modules := {}
  let mut tags : Std.HashSet String := {"Ok","Err"}
  let mut qualifiedTypes : Bool := g.modules.size > 1
  for unit in g.modules do
    let mut table : Std.HashMap String Decl := {}
    for d in unit.parsed.declarations do
      match d.value with
      | .projection members _ =>
        for name in members do
          table := table.insert name.text {d with name}
      | .sum arms =>
        for (tag,_) in arms do tags := tags.insert tag.text
        table := table.insert d.name.text d
      | _ => table := table.insert d.name.text d
      if d.isPublic && (d.value matches .record _ | .resource _) then qualifiedTypes := true
    let imports := unit.parsed.imports.foldl (fun m i => m.insert i.alias.text i.path.text) ({} : Std.HashMap String String)
    modules := modules.insert unit.parsed.name.text ⟨unit,imports,table⟩
  return ⟨g.root,modules,tags,qualifiedTypes⟩

def isType : DeclValue → Bool
  | .domain .. | .record .. | .sum .. | .resource .. => true
  | _ => false

def Names.canonical (names : Names) (module name : String) (type : Bool) : String :=
  if name.contains '.' then "$call_" ++ Identifier.component module ++ "_" ++ Identifier.component name
  else if (if type then names.qualifiedTypes else module != names.root) then module ++ "." ++ name else name

def Scope.problem (s : Scope) (t : Token) (code msg : String) : Except String α :=
  failAt s.unit.label t.toSite code msg

/-- Resolve an imported member against the named import, never by searching the
    global declaration table. A local missing spelling can still be an outcome tag. -/
def member (names : Names) (scope : Scope) (t : Token) : Except String (Scope × String × Option Decl) := do
  let some (alias,n) := Identifier.qualified t.text | return (scope,t.text,scope.declarations[t.text]?)
  let missing := "qualified name requires an imported qualifier and member"
  if alias.contains '.' then scope.problem t "S_IMPORT" missing
  -- A caller-local projection carries this module's full-word domain.
  if let some d := scope.declarations[t.text]? then return (scope,t.text,some d)
  let some target := scope.imports[alias]? | scope.problem t "S_IMPORT" missing
  let some target := names.modules[target]? |
    scope.problem t "S_IMPORT" s!"imported module '{target}' is unavailable"
  let some d := target.declarations[n]? |
    scope.problem t "S_VISIBILITY" s!"member '{n}' is unavailable in module '{target.unit.parsed.name.text}' ({target.unit.label})"
  unless d.isPublic do
    let location := s!"{target.unit.label}:{d.name.line}:{d.name.column}"
    scope.problem t "S_VISIBILITY" <| Source.privateMemberMessage "member" t.text location
      "Mark the declaration 'pub' to export it or use a public member of that module."
  return (target,n,some d)

def typeName (names : Names) (s : Scope) (t : Token) : Except String Token := do
  let declared := fun n => s.declarations[n]?.any (fun d => isType d.value)
  if (Intrinsic.lookup? t.text declared).isSome then return t
  let (owner,n,d) ← member names s t
  unless d.any (fun d => isType d.value) do s.problem t "S_TYPE" s!"unknown type {t.text}"
  return {t with text := names.canonical owner.unit.parsed.name.text n true}

def typeRef (names : Names) (s : Scope) : TypeRef → Except String TypeRef
  | .named t => .named <$> typeName names s t
  | .host t => pure (.host t)
  | .result ok err => do return .result (← typeName names s ok) (← typeName names s err)

/-- A template binder is lexical type syntax, never a global domain declaration.
    Free references still pass through the ordinary visibility/name authority. -/
def scopedTypeName (names : Names) (s : Scope) (parameters : Array Token)
    (t : Token) : Except String Token :=
  if parameters.any (·.text == t.text) then pure t else typeName names s t

def scopedTypeRef (names : Names) (s : Scope) (parameters : Array Token) :
    TypeRef → Except String TypeRef
  | .named t => .named <$> scopedTypeName names s parameters t
  | .host t => pure (.host t)
  | .result ok err => do
    let ok ← scopedTypeName names s parameters ok
    let err ← scopedTypeName names s parameters err
    return .result ok err

private def annotation (names : Names) (s : Scope) (parameters : Array Token)
    (t : Token) : Except String Token := do
  -- Syntax retains the structured spelling for local annotations as a single token.
  if t.text.startsWith "Result[" then
    if let [ok,err] := ((t.text.drop 7).dropRight 1).splitOn "," then
      let ty ← scopedTypeRef names s parameters (.result {t with text := ok} {t with text := err})
      return {t with text := ty.spelling}
  if t.text.startsWith "host " then return t
  scopedTypeName names s parameters t

def functionName (names : Names) (s : Scope) (t : Token) : Except String Token := do
  let (owner,n,d) ← member names s t
  unless d.any (fun d => !isType d.value) do s.problem t "S_NAME" s!"unknown function {t.text}"
  return {t with text := names.canonical owner.unit.parsed.name.text n false}

def callName (names : Names) (s : Scope) (t : Token) : Except String Token := do
  if let some lane := Lanes.resolve? t (s.imports.contains "lane") then return lane
  let (owner,n,d) ← member names s t
  let tag := names.tags.contains t.text
  if let some decl := d then
    unless decl.value matches .domain .. | .record .. | .function .. | .projection .. do
      s.problem t "S_NAME" s!"unknown function {t.text}"
    return {t with text := names.canonical owner.unit.parsed.name.text n (isType decl.value), role := .spelling t.text}
  if t.text == "Word" || (Intrinsic.integer? t.text).isSome then return {t with role := .numeric}
  if tag then return {t with text := names.canonical owner.unit.parsed.name.text n false,role := .spelling t.text}
  s.problem t "S_NAME" s!"unknown function {t.text}"

def rewrite (ns : Names) (s : Scope) (parameters : Array Token) : NameRewrite where
  call := fun t =>
    if parameters.any (·.text == t.text) then pure {t with role := .spelling t.text}
    else callName ns s t
  annotation := annotation ns s parameters
  field e _ := do
    if let .name t := e then
      if s.imports.contains t.text then s.problem t "S_UNSUPPORTED" "imported members are types or direct calls in this profile"

def declaration (ns : Names) (s : Scope) (d : Decl) : Except String Decl := do
  let key := fun (t : Token) (type : Bool) => {t with text := ns.canonical s.unit.parsed.name.text t.text type}
  let value ← match d.value with
    | .domain lo hi => pure (.domain lo hi)
    | .sum arms => do pure <| .sum (← arms.mapM fun (n,ts) => do return (n,← ts.mapM (typeRef ns s)))
    | .record fields => do pure <| .record (← fields.mapM fun (n,ty) => do return (n,← typeRef ns s ty))
    | .resource finalizer => do pure <| .resource (← finalizer.mapM (functionName ns s))
    | .projection ms ty => do pure <| .projection (ms.map (key · false)) (← typeRef ns s ty)
    | .implements .. => s.problem d.name "S_SIGNATURE" "implements requires a package interface"
    | .function f => do
      let params ← f.params.mapM fun p => do return {p with type := ← p.type.mapM (scopedTypeRef ns s f.typeParameters)}
      let body ← match f.body with
        | .framed p lines => do
          let ls ← lines.mapM fun ln => do
            let content ← Source.Targets.mapInstruction ln.content fun n => do
              return (← functionName ns s ((Site.atPosition ln.number ln.column).token n)).text
            return {ln with content}
          pure (.framed p ls)
        | .statements b => do pure <| .statements (← b.mapM (rewrite ns s f.typeParameters).stmt)
        | .forwarding t bs => do
          unless t.text.contains '.' do s.problem t "S_FORWARD" "forwarding requires an imported public function"
          pure <| .forwarding (← functionName ns s t) bs
        | other => pure other
      pure <| .function {f with params, result := ← f.result.mapM (scopedTypeRef ns s f.typeParameters), body}
  return {d with value, name := key d.name (isType d.value)}

end Resolve
end Vive.Surface
