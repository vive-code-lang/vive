-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import Vive.Surface.Document
import Vive.Surface.Elaboration.Scheme

/-! Collect shared declarations from a parsed module. Check each numeric
    scheme and retain its authored definition for downstream callers. -/
namespace Vive.Surface.Package

def singleton? (xs : Array α) : Option α :=
  if h : xs.size = 1 then some xs[0] else none

def schemeSlot (binder : Token) : Option TypeRef → Bool
  | some (.named n) => n.text == binder.text || Intrinsic.boolean n.text
  | _ => false

def schemeForm (d : Decl) (f : FunctionDecl) (binder : Token) :=
  d.isPublic && f.effects.isNone && f.exits.isEmpty && (f.body matches .statements _) &&
    schemeSlot binder f.result && f.params.all (fun p => p.mode == .value && schemeSlot binder p.type)

/-- Each required payload contains one self-contained numeric definition with
    value inputs in its binder or intrinsic Bool. -/
def schemeHeader (path : String) (source : ParsedModule) : Result Decl := do
  unless source.imports.isEmpty do throw s!"{path}: package schemes must be self-contained"
  let some d := singleton? source.declarations | throw s!"{path}: a package scheme unit must contain one definition"
  let .function f := d.value | throw s!"{path}: expected a Source scheme definition"
  let some binder := singleton? f.typeParameters | throw s!"{path}: expected one numeric binder"
  unless schemeForm d f binder do
    throw s!"{path}: package schemes require a pure public Source definition with binder/Bool inputs and result"
  return d

/-- A required definition is checked in isolation. Its fixed names must
    still denote intrinsics in the completed module. -/
def Interface.bindScheme (m : Interface) (d : Decl) : Result Unit := do
  if m.types.isEmpty then return
  let .function f := d.value | unreachable!
  let binder := f.typeParameters[0]!.text
  let fixed := fun t : Token => do
    if t.text != binder && m.types.contains t.text then
      failAt (m.procedureSite d.name.text).1 t.toSite "S_UNSUPPORTED" s!"package scheme {d.name.text} depends on nominal type {t.text}"
    return t
  for ref in (f.params.map (·.type)).push f.result do
    let some (.named t) := ref | unreachable!
    discard <| fixed t
  let names : NameRewrite := {
    call := fixed
    annotation := fixed
    selector := fun owner field => do
      if let some (name,none) := endpointHead? owner field then discard <| fixed name
      return field.role
  }
  let .statements body := f.body | unreachable!
  for stmt in body do discard <| names.stmt stmt

def schemeText (path : String) (document : Authoring.Document) (unit : ParsedModule) (d : Decl) : Result String := do
  let some first := document.characterOffset? d.span.1.toSite |
    throw s!"{path}: invalid authored scheme declaration coordinates"
  let some last := document.characterOffset? d.span.2.toSite |
    throw s!"{path}: invalid authored scheme declaration coordinates"
  let stop := last+d.span.2.text.length
  unless first <= last && stop <= document.characterLength do
    throw s!"{path}: invalid authored scheme declaration extent"
  let definition := document.extractCharacters first stop
  return "module " ++ unit.name.text ++ ";\n" ++ definition ++ "\n"

def isolatedScheme (unit : ParsedModule) (d : Decl) := {unit with imports := #[], declarations := #[d]}

def sourceScheme (path : String) (document : Authoring.Document) (unit : ParsedModule) (d : Decl) : Result SourceScheme := do
  let isolated := isolatedScheme unit d
  discard <| schemeHeader path isolated
  let source ← schemeText path document unit d
  return ⟨source,isolated,← Elaboration.checkScheme path isolated d⟩

def Interface.collectImport (path : String) (m : Interface) (i : ImportDecl) : Result Interface := do
  let imports ← bindImport path i.alias.toSite m.imports i.alias.text i.path.text
  return {m with imports}

/-- Numeric declarations in the same unit share a lazily indexed document. -/
def Interface.collectDeclaration (source : ParsedModule) (path : String) (body : Bool) (sourceText : String)
    (state : Interface × Option Authoring.Document) (d : Decl) : Result (Interface × Option Authoring.Document) := do
  let (m,document) := state
  match d.value with
  | .implements .. | .projection .. => return state
  | .function f =>
    let m := m.noteProcedure d.name.text path d.name.toSite (!d.isPublic)
    if body && !d.isPublic then return (m,document)
    if !f.typeParameters.isEmpty then
      unless body && !sourceText.isEmpty do
        failAt path d.name.toSite "S_UNSUPPORTED" "a package scheme requires an authored Source definition"
      if m.schemes.contains d.name.text || m.members.contains d.name.text ||
          m.types.contains d.name.text || m.core.contains d.name.text || m.forwards.contains d.name.text then
        failAt path d.name.toSite "S_DUPLICATE" "duplicate shared scheme declaration"
      let doc := match document with
        | some doc => doc
        | none => Authoring.Document.ofString sourceText
      let payload ← sourceScheme path doc source d
      return ({m with schemes := m.schemes.insert d.name.text payload},some doc)
    if !body && !(f.body matches .signature) then
      failAt path d.name.toSite "S_SIGNATURE" "a package interface declares procedures without bodies"
    if f.body matches .forwarding .. then
      if m.members.contains d.name.text || m.forwards.contains d.name.text then
        failAt path d.name.toSite "S_DUPLICATE" s!"duplicate shared declaration {d.name.text}"
      return ({m with forwards := m.forwards.insert d.name.text d,order := m.order.push d.name.text},document)
    let m ← m.insertMember (← declaredMember path d f)
    return (m,document)
  | _ =>
    if m.types.contains d.name.text || m.schemes.contains d.name.text then failAt path d.name.toSite "S_DUPLICATE" s!"duplicate shared type {d.name.text}"
    return ({m with types := m.types.insert d.name.text d},document)

def Interface.collect (m : Interface) (source : ParsedModule) (path : String) (body : Bool)
    (sourceText : String := "") : Result Interface := do
  if source.name.text != m.name then failAt path source.name.toSite "S_MODULE" s!"expected module {m.name}, found {source.name.text}"
  let m ← source.imports.foldlM (Interface.collectImport path) m
  let (m,_) ← source.declarations.foldlM (Interface.collectDeclaration source path body sourceText) (m,none)
  return m

end Vive.Surface.Package
