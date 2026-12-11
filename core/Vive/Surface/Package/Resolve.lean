-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Surface.Lanes
import Vive.Surface.Package.Interface
import Vive.Surface.Types
import Vive.Surface.Resolve.Parameters
import Vive.Surface.Resolve.Rewrite

namespace Vive.Surface.Package

/-- A file-local procedure has a fourth component for its source path. -/
def unitSymbol (m : Interface) (path name : String) := physicalName [m.package,m.name,path,name]

def builtinType? (label : String) (mode : ParamMode) : Option Ty := do
  let binding ← Intrinsic.lookup? label
  match binding.type label,mode with
  | .view .bytes,.edit => some (.view .mutableBytes)
  | .view kind,.view => some (.view kind)
  | .view _,_ => none
  | ty,_ => some ty

def Scope.named (s : Scope) (m : Interface) (mode : ParamMode) (name : String) : Result Ty := do
  if let some ty := (s.builtin? m name).bind (fun (_,label) => builtinType? label mode) then return ty
  let (owner,decl) ← s.type m name
  return Ty.named (memberName owner.package owner.name decl.name.text)

def Scope.resolveTy (s : Scope) (m : Interface) (t : TypeRef) (mode := ParamMode.value) : Result Ty := do
  match t with
  | .named n => s.named m mode n.text
  | .host n => return .host n.text
  | .result a b => return .result (← s.named m mode a.text) (← s.named m mode b.text)

def Scope.resolveRef (s : Scope) (m : Interface) (r : TypeRef) (mode := ParamMode.value) : Result TypeRef := do
  let ty ← s.resolveTy m r mode
  match r,ty with
  | .named n,_ => return .named {n with text := ty.spelling}
  | .result a b,.result ta tb => return .result {a with text := ta.spelling} {b with text := tb.spelling}
  | _,_ => return r

structure Names where
  scope : Scope
  owner : Interface
  file : String
  privateNames : Std.HashMap String String := {}

def Names.local (ctx : Names) (name : String) : String := Id.run do
  if let some id := ctx.privateNames[name]? then return id
  if ctx.owner.types.contains name || ctx.owner.members.contains name || ctx.owner.schemes.contains name then return memberName ctx.owner.package ctx.owner.name name
  return ctx.owner.core.getD name name

def Names.typeNames (ctx : Names) : Frame.TypeNames := Id.run do
  let mut names := ctx.owner.nominals
  for (alias,mod) in ctx.owner.imports do
    if let .ok owner := ctx.scope.module? mod then
      for (n,sym) in owner.nominals do names := names.insert (alias ++ "." ++ n) sym
  return names

/-- An explicit import chooses the same owner as a shared type or
    logical forwarding declaration. Self qualification is the fallback. -/
def Names.qualifiedModule (ctx : Names) (qualifier : String) (site : Site) : Result Interface := do
  if let some key := ctx.owner.imports[qualifier]? then return ← ctx.scope.module? key
  if qualifier == ctx.owner.name then return ctx.owner
  failAt ctx.file site "S_IMPORT" s!"module {qualifier} is not imported"

def Names.hiddenProcedure? (ctx : Names) (n : String) : Option (String × Site) := do
  let (qualifier,name) ← qualified n
  let owner ← (ctx.qualifiedModule qualifier (Site.atPosition 0 0)).toOption
  owner.privateSite? name (owner.origin != ctx.owner.origin)

def Names.resolve (ctx : Names) (t : Token) : Result Token := do
  if t.text.startsWith "mixed_" && ctx.local t.text == t.text then
    failAt ctx.file t.toSite "S_VISIBILITY" s!"unknown or private member {ctx.owner.name}.{t.text}"
  if let some id := ctx.privateNames[t.text]? then return {t with text := id}
  let some (qualifier,name) := qualified t.text | return {t with text := ctx.local t.text}
  let module ← ctx.qualifiedModule qualifier t.toSite
  module.checkVisibility name ctx.file t.toSite (module.origin != ctx.owner.origin)
  if module.members.contains name || module.schemes.contains name then
    return {t with text := memberName module.package module.name name}
  if let some d := module.types[name]? then
    if module.origin != ctx.owner.origin && !d.isPublic then throw s!"{ctx.file}:{t.line}: {module.name}.{name} is private"
    return {t with text := memberName module.package module.name name}
  if let some sym := module.core[name]? then return {t with text := sym}
  throw s!"{ctx.file}:{t.line}: unknown or private member {qualifier}.{name}"

/-- Preserve lexical template binders without changing resolution of free
    names, package visibility, or concrete shared interface contracts. -/
private def Names.scopedName (ctx : Names) (parameters : Array Token) (t : Token) : Result Token :=
  if parameters.any (·.text == t.text) then pure t else ctx.resolve t

def Names.scopedRef (ctx : Names) (parameters : Array Token) (ref : TypeRef)
    (mode := ParamMode.value) : Result TypeRef := do
  if parameters.isEmpty then return ← ctx.scope.resolveRef ctx.owner ref mode
  let named := fun t : Token => do
    -- Canonicalizing bool to Bool here would capture it under [Bool].
    if parameters.any (·.text == t.text) || ctx.owner.builtin t.text then return t
    let ty ← ctx.scope.named ctx.owner mode t.text
    return {t with text := ty.spelling}
  match ref with
  | .named t => return .named (← named t)
  | .result ok err => return .result (← named ok) (← named err)
  | _ => ctx.scope.resolveRef ctx.owner ref mode

def Names.rewrite (ctx : Names) (parameters : Array Token) : NameRewrite := {
  call := fun t => do
    if let some lane := Lanes.resolve? t (ctx.owner.imports.contains "lane") then return lane
    return {← ctx.scopedName parameters t with role := .spelling t.text}
  annotation := fun t => do
    if t.text.startsWith "Result[" then
      if let [ok,err] := ((t.text.drop 7).dropRight 1).splitOn "," then
        let ty ← ctx.scopedRef parameters (.result {t with text := ok} {t with text := err})
        return {t with text := ty.spelling}
    if ctx.owner.builtin t.text then return t
    return ← ctx.scopedName parameters t
  field := fun root _ => do
    if let .name n := root then
      if ctx.owner.imports.contains n.text then
        failAt ctx.file n.toSite "S_UNSUPPORTED" "imported members are types or direct calls in this profile"
}

def resolvedBody (ctx : Names) (parameters : Array Token) : FunctionBody → Result FunctionBody
  | .framed p lines => do
    let ls ← lines.mapM fun ln => do
      let content ← Source.Targets.mapInstruction ln.content fun n => do
        return (← ctx.resolve ((Site.atPosition ln.number ln.column).token n)).text
      return {ln with content}
    pure (.framed p ls)
  | .statements b => do pure <| .statements (← b.mapM (ctx.rewrite parameters).stmt)
  | .forwarding n args => do
    let args ← args.mapM fun (t,e) => do return (t,← (ctx.rewrite parameters).expr e)
    pure <| .forwarding (← ctx.resolve n) args
  | other => pure other

/-- A required scheme has a self-contained header. Keep its exact names
    so resolving an intrinsic spelling cannot capture the lexical binder. -/
def resolvedFn (ctx : Names) (f : FunctionDecl) (required := false) : Result FunctionDecl := do
  let params ← if required then pure f.params else f.params.mapM fun p => do
    return {p with type := ← p.type.mapM (ctx.scopedRef f.typeParameters · p.mode)}
  let result ← if required then pure f.result else f.result.mapM (ctx.scopedRef f.typeParameters ·)
  let body ← resolvedBody ctx f.typeParameters f.body
  return {f with params,result,body}

def resolveTypeDecl (ctx : Names) (d : Decl) : Result Decl := do
  let values ← match d.value with
    | .domain lo hi => pure (.domain lo hi)
    | .record fs => do pure <| .record (← fs.mapM fun (n,t) => do return (n,← ctx.scope.resolveRef ctx.owner t))
    | .sum arms => do pure <| .sum (← arms.mapM fun (n,ts) => do return (n,← ts.mapM (ctx.scope.resolveRef ctx.owner ·)))
    | .resource n => do pure <| .resource (← n.mapM ctx.resolve)
    | .projection names t => do pure <| .projection (← names.mapM ctx.resolve) (← ctx.scope.resolveRef ctx.owner t)
    | t => pure t
  return {d with name := ← ctx.resolve d.name,value := values}

/-- Resolved public and private nominal declarations are shared by signatures from either
    language; retain source visibility even for modules read from a compiled object. -/
def typeUnit (s : Scope) (m : Interface) : Result ParsedModule := do
  let ctx : Names := ⟨s,m,m.path,{}⟩
  let decls ← m.types.toList.mapM fun (_,d) => resolveTypeDecl ctx d
  return {name := textToken m.origin,imports := #[],declarations := decls.toArray}

def resolvedSignature (s : Scope) (m : Interface) (f : Member) : Result FunctionType := do
  let params ← f.params.mapM fun p => do return (p.name.text,← s.resolveTy m p.type.get! p.mode)
  return {params, result := ← s.resolveTy m f.result, modes := f.params.map (·.mode), effects := f.effects.map (·.text)}

def addSignature (s : Scope) (m : Interface) (env : TypeEnv) (n : String) : Result TypeEnv := do
  let signature ← resolvedSignature s m m.members[n]!
  let symbol := memberName m.package m.name n
  let env := {env with signatures := env.signatures.insert symbol signature}
  if let .result (.named role) _ := signature.result then
    if m.residents.contains role then
      return {env with residentProducers := env.residentProducers.insert symbol role}
  return env

/-- Core implementations and external logical imports contribute signatures only. -/
def addSignatures (s : Scope) (env : TypeEnv) : Result TypeEnv := do
  let mut env := env
  for (_,m) in s.modules do
    for (name,parent,index) in m.residents do
      let role : ResidentRole := {parent := .named parent, parentInput := index, kind := .anchored, carrier := m.carriers[name]!}
      env := {env with residents := env.residents.insert name role}
  s.modules.foldM (init := env) fun current _ m => m.order.foldlM (addSignature s m) current

def unitNames (m : Interface) (file : String) (unit : ParsedModule) : Std.HashMap String String := Id.run do
  let mut privateNames := {}
  for d in unit.declarations do
    if let .function f := d.value then
      let localBody := !d.isPublic && (f.body matches .statements .. | .forwarding ..)
      unless m.members.contains d.name.text || m.schemes.contains d.name.text || (m.core.contains d.name.text && !localBody) do
        privateNames := privateNames.insert d.name.text (unitSymbol m file d.name.text)
  return privateNames

/-- Calls use the shared grant even when the chosen implementation
    needs less authority. Its explicit bound still applies to its body. -/
def sharedBody (file : String) (shared : Member) (name : Token) (f : FunctionDecl) : Result FunctionDecl := do
  if f.effects.any (·.any (·.text == "spawn")) && !shared.effects.any (·.text == "spawn") then
    failAt file name.toSite "S_EFFECT" "implementation declares spawn outside its shared contract"
  return {f with effects := some shared.effects,implementationEffects := f.effects}

def linkFunction (ctx : Names) (d : Decl) (f : FunctionDecl) : Result Decl := do
  let m := ctx.owner
  let n ← ctx.resolve d.name
  let f := if (f.body matches .signature) && !m.members.contains d.name.text then
    {f with body := .provider d.name #[]} else f
  let required := m.schemes.contains d.name.text
  let declaredPublic := required || (m.members[d.name.text]?.map (·.public)).getD false
  return {d with name := n,isPublic := declaredPublic,value := .function (← resolvedFn ctx f required)}

def linkDeclaration (ctx : Names) (d : Decl) : Result Decl := do
  let m := ctx.owner
  let file := ctx.file
  let f ← match d.value with
    | .function f => match m.members[d.name.text]? with
      | some entry => if d.isPublic || m.privateFinalizers.contains d.name.text then pure f else sharedBody file entry d.name f
      | none => pure f
    | .implements ns b => do
      let some entry := m.members[d.name.text]? | throw s!"{file}:{d.name.line}: no declaration for {d.name.text}"
      if ns.size != entry.params.size then failAt file d.name.toSite "S_ARITY" s!"{d.name.text} expects {entry.params.size} parameters"
      let params ← Resolve.renameParameters m.path entry.params ns
      pure {params, result := entry.result, effects := some entry.effects, exits := entry.exits, body := .statements b}
    | _ => return ← resolveTypeDecl ctx d
  linkFunction ctx d f

def linkContext (scope : Scope) (m : Interface) (file : String) (unit : ParsedModule)
    (frameCalls : Std.HashMap String String) : Names :=
  let privateNames := frameCalls.fold (fun names n id => names.insert n id) (unitNames m file unit)
  ⟨scope,m,file,privateNames⟩

/-- A shared signature can be implemented by a body with its own parameter names.
    Its type and both return frames continue to come from the interface. -/
def linked (scope : Scope) (m : Interface) (file : String) (unit : ParsedModule)
    (frameCalls : Std.HashMap String String := {}) : Result ParsedModule := do
  let ctx := linkContext scope m file unit frameCalls
  let decls ← unit.declarations.mapM (linkDeclaration ctx)
  return {unit with name := {unit.name with text := m.origin},declarations := decls}

end Vive.Surface.Package
