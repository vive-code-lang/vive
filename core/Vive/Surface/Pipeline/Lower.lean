-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pipeline.Model
import Vive.Surface.Body
import Vive.Surface.Export.Sharing
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Lowering.Layout
import Vive.Surface.Ownership.Carriers

/-! Lower checked functions into the supplied physical layouts. Keep
    generated declarations with the units that define their types. -/
namespace Vive.Surface.Pipeline

def collectBody (p : Pipeline) (layouts : Std.HashMap String ProcedureLayout)
    (state : GeneratedHelpers × Declarations) (f : CheckedFunction) : Except String (GeneratedHelpers × Declarations) := do
  let (helpers,byPath) := state
  let .function decl := f.decl.value | return state
  unless decl.body matches .statements .. | .framed .. do return state
  let name := f.decl.name.text
  let some layout := layouts[name]? | failAt f.path f.decl.name.toSite "S_SIGNATURE" s!"missing physical frame for {name}"
  let group ← lowerProcedureGroup f.path p.checked.types f layout layouts p.providers (p.operandTemps name)
  let (seen,group) := helpers.collect group f.path
  return (seen,byPath.alter f.path fun ds => some (ds.getD #[] ++ group))

def nominalUnits (p : Pipeline) : Declarations := Id.run do
  let types := p.checked.types
  let nominals := Ownership.declarations p.checked
  if nominals.isEmpty then return {}
  -- A private product or variant must live with its constructors. The
  -- first file of a package need not be the file introducing that type.
  let mut homes : Std.HashMap String String := {}
  for (path,unit) in p.units do
    for d in unit.declarations do
      let ty := match types.signatures[d.name.text]? with
        | some sig => sig.result
        | none => .named d.name.text
      if let some raw := Ownership.coreType? types ty then
        if !homes.contains raw || d.value matches .record .. | .sum .. then
          homes := homes.insert raw path
  let mut declarations : Std.HashMap String (Array Source.Declaration) := {}
  for d in nominals do
    let path := homes.getD (Frame.TypeNames.declared? d).get! p.units[0]!.1
    declarations := declarations.alter path fun ds => some ((ds.getD #[]).push d)
  return declarations

/-- Materialize exactly the implementations supplied by this source set. External signatures
    remain links to their provider or package. Generated task helpers follow their parent. -/
def lowerUnits (p : Pipeline) (layouts : Std.HashMap String ProcedureLayout) :
    Except String (Array (String × Array Source.Declaration)) := do
  let (_,bodies) ← p.checked.functions.foldlM (p.collectBody layouts) ({},{})
  let byPath := p.nominalUnits.fold (fun out path ds => out.insert path (ds ++ out.getD path #[])) bodies
  return p.units.map fun (path,_) => (path,byPath.getD path #[])

def layouts (p : Pipeline) (symbol : CheckedFunction → String) (visible : CheckedFunction → Bool) :=
  p.checked.functions.foldl (init := ({} : Std.HashMap String ProcedureLayout)) fun m f =>
    m.insert f.decl.name.text (defaultLayout p.checked.types f (symbol f) (!visible f))

end Vive.Surface.Pipeline
