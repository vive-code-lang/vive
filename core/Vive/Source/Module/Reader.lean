-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies
import Vive.Source.ExpressionResults
import Vive.Source.Module.Files
import Vive.Source.Module.Frame

/-! Translate standalone text or the prepared declarations of a captured
    file. Collect errors and modules in source order. -/
namespace Vive.Source

def bodyContext (file : Option String) (imports : FrameInterface) (prepared : FrameSource) : Bodies.Context :=
  let raw := prepared.localScope imports
  let sites := prepared.expansion.map (·.sites) |>.getD #[]
  {file,headers := prepared.headers,procedures := prepared.procedures,interfaces := prepared.interfaces,
   sites,raw,lexical := raw.forBody sites}

/-- An issued key can name a layout or a type. Source and packed
    providers retain the header of the type that claims the key. -/
def checkFrameNames (frames : Std.HashMap String FrameSyntax.Frame)
    (typeSite : String → Option Line) : Except String Unit := do
  for (key,f) in frames do
    if let some site := typeSite key then
      site.problem s!"type '{f.name}' conflicts with a frame. Rename one declaration."

def FrameSource.checkNames (prepared : FrameSource) (imports : FrameInterface) : Except String Unit := do
  let own := prepared.scope.calls
  -- A failed alias scope cannot supply layout and operand types to logical bodies.
  unless prepared.headers.isEmpty do
    if let some aliases := imports.calls.aliasScope then discard aliases.get
  checkFrameNames prepared.scope.calls.frames fun key =>
    (own.typeOrigins.getD key []).head? <|> (imports.calls.typeOrigins.getD key []).head?
  for (_,target,site) in own.methods do
    unless own.contains target || imports.calls.contains target ||
        (own.memberTarget? target).isSome || (imports.calls.memberTarget? target).isSome do
      site.problem s!"unknown method '{target}'"

def coreBodies (source : String) (file : Option String) (imports : FrameInterface)
    (prepared : FrameSource) : Except String Module := do
  prepared.checkNames imports
  let ctx := bodyContext file imports prepared
  ctx.read source

def standaloneFrame (source : String) (file : Option String) (imports : FrameInterface) :
    Except String FrameSource := do
  unless needsFrameImports source do return {}
  let p ← prepareFrame source file imports.templates false {inputs? := imports.inputs?} imports.codes
  p.inferResults file imports

def parseCore (source : String) (file : Option String := none) (imports : FrameInterface := {})
    (prepared? : Option FrameSource := none) : Except String Module := do
  let prepared ← match prepared? with
    | some p => pure p
    | none => standaloneFrame source file imports
  if let some expanded := prepared.expansion then
    let m ← (coreBodies expanded.source file imports prepared).mapError (expanded.locateError file)
    return {m with declarations := m.declarations.map (locateDeclaration expanded)}
  coreBodies source file imports prepared

/-- Standalone text and captured files use the same declaration and body reader. -/
def parse (source : String) (file : Option String := none) : Except String Module := do
  parseCore (← Comments.read (file.getD "<source>") source) file

def FileNames.frameNames (names : FileNames) : Option FrameInterface → List (String × String)
  | none => names.own.nominals.toList
  | some inputs => if inputs.calls.frames.isEmpty then [] else
    names.nominals.fold (init := []) fun out n key =>
      if inputs.calls.frames.contains key then (n,key) :: out else out

/-- Preserve logical package origins when relabeling an already admitted module. -/
def Files.moduleAt (files : Files) (path text : String) (origin : Option (String → String) := none) : Except String Module := do
  let names := files.names[path]?
  let imports := files.frameImports[path]?
  let prepared := files.preparedFrames[path]?
  -- Binding leaves plain files without an imported scope. Only uncaptured
  -- text still needs a scan to decide whether to collect declarations.
  let m ← (match imports with
    | none => if names.isSome then coreBodies text (some path) {} {} else parseCore text (some path)
    | some scope => parseCore text (some path) scope prepared)
  let env := (imports.getD {}).calls
  let calls := prepared.elim env fun p => env.withLocals p.scope.calls
  let m ← names.elim (pure m) (·.link m calls)
  let m := {m with dependencies := files.dependencies[path]?.getD [], frameNames := (names.getD {}).frameNames imports}
  let some name := origin | return m
  let label := some (name path)
  -- An expanded instruction can belong to a template in another source file.
  let locate := fun (l : Line) => {l with file := if l.file == some path then label else l.file.map name}
  -- Indexed editors can already have individual slots from a named frame.
  let relocate := fun (p : Procedure) =>
    {p with frame.entry := p.frame.entry.map fun
      | .slot f@{brand := some b,..} => .slot {f with brand := some {b with owner := name b.owner}}
      | f => f}
  return {m with file := label, declarations := m.declarations.map fun d =>
    {d with header := locate d.header, body := d.body.map locate, procedure := d.procedure.map relocate,
            callSites := d.callSites.map fun (i,fs) => (i,fs.map (·.map name))}}

/-- Schedule translations in source order. The collector can defer a
    diagnostic until its caller has checked that file's package boundary. -/
def Files.mapModules (files : Files) (origin : Option (String → String))
    (collect : String × String → Except String Module → Except String α) : Except String (List α) := do
  let rows ← Surface.orderedMap files.texts.toArray fun src =>
    collect src (files.moduleAt src.1 src.2 origin)
  return rows.toList

def Files.modules (files : Files) : Except String (List Module) :=
  files.mapModules none fun _ result => result

end Vive.Source
