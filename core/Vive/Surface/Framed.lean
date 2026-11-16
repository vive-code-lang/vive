-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pipeline

namespace Vive.Surface

open Source (Signature Formal)

private def physicalType (carrier : Option String) : Option (Ty × ParamMode) :=
  match carrier with
  | some "word" => some (.named "Word",.value)
  | some "bytes" => some (.view .bytes,.view)
  | some "mutbytes" => some (.view .mutableBytes,.edit)
  | some "span" => some (.view .words,.view)
  | _ => none

private def surfaceTypeRef (s : Site) (ty : Ty) := TypeRef.named (s.token ty.spelling)

private def callable (frame : Signature) : Option FunctionType := do
  let args := frame.formals
  let out ← args.getLast?
  guard (!out.live && out.type == some "word" && frame.ok.inheritEntry && frame.ok.fields == [out.name] &&
    frame.err.inheritEntry && frame.err.fields.isEmpty && args.dropLast.all (·.live) && args.length == frame.entry.length)
  let params ← args.dropLast.mapM fun f => do
    let (ty,mode) ← physicalType f.type
    return ((f.name,ty),mode)
  return {params := (params.map (·.1)).toArray, modes := (params.map (·.2)).toArray, result := .named "Word"}

private def callLayout (p : Source.Procedure) : ProcedureLayout :=
  { name := p.name, frame := p.frame, inputs := (p.frame.formals.dropLast.map fun f => #[f.name]).toArray
    outputs := #[p.frame.formals.getLast!.name], checkedInputs := true }

private def adapt (path : String) (p : Source.Procedure) (dest : Option String) (site : Site)
    (body : Array Stmt) : Except String (Decl × ProcedureLayout) := do
  unless validName p.name && p.name != "Word" && p.name != "Bool" do
    failAt path site "S_SYNTAX" s!"invalid Surface procedure name {p.name}"
  let fs := p.frame.formals
  if fs.length != p.frame.entry.length then failAt path site "S_SIGNATURE" "a physical body requires ordinary input places"
  let vacant := fs.filter (!·.live)
  let result ← match dest with
    | some name =>
      unless vacant.isEmpty && fs.any (fun f => f.name == name && f.type == some "word" && !f.byValue) &&
          (p.frame.ok.inheritEntry || p.frame.ok.fields.contains name) do
        failAt path site "S_SIGNATURE" "the return destination must be a retained writable word"
      pure name
    | none =>
      let [one] := vacant | failAt path site "S_SIGNATURE" "expected one fresh word result"
      unless one.type == some "word" && p.frame.ok.fields.contains one.name && !p.frame.err.fields.contains one.name do
        failAt path site "S_SIGNATURE" "a value body initializes one fresh word on success"
      pure one.name
  let mut params := #[]
  let mut inputs := #[]
  for f in fs do
    unless f.live do continue
    unless validName f.name do failAt path site "S_SYNTAX" s!"invalid Surface parameter name {f.name}"
    let some (ty,mode) := physicalType f.type | failAt path site "S_SIGNATURE" s!"unsupported Surface parameter {f.name}"
    params := params.push {name := site.token f.name,mode,type := some (surfaceTypeRef site ty)}
    inputs := inputs.push #[f.name]
  let fn := {params, result := some (surfaceTypeRef site (.named "Word")), body := .statements body : FunctionDecl}
  return ({name := site.token p.name,isPublic := false,value := .function fn},{name := p.name,frame := p.frame,inputs,outputs := #[result],checkedInputs := true})

/-- A Core frame supplies the parameter/return contracts of a normal Surface
    function. Resolve all framed signatures once, then elaborate their bodies together. -/
def lowerFramedBodies (path : String) (file : Option String) (decls : Array Source.Declaration)
    (bodies : Array (Nat × Option String × Nat × String)) : Except String (Array Source.Declaration) := do
  let mut env : TypeEnv := {domains := ({} : Std.HashMap String NumericDomain).insert "Word" ⟨0,wordMax⟩}
  let mut links : Std.HashMap String ProcedureLayout := {}
  for decl in decls do
    let some proc := decl.procedure | continue
    if let some signature := callable proc.frame then
      env := {env with signatures := env.signatures.insert proc.name signature}
      links := links.insert proc.name (callLayout proc)
  let mut parsed := #[]
  let mut positions : Std.HashMap String Nat := {}
  let mut uncallable : Std.HashSet String := {}
  let mut layouts := links
  for (i,dest,line,source) in bodies do
    let p := decls[i]!.procedure.get!
    let (decl,layout) ← adapt path p dest (Site.atPosition line 1) (← parseBody path source line)
    parsed := parsed.push decl
    if !links.contains p.name then uncallable := uncallable.insert p.name
    layouts := layouts.insert p.name layout
    positions := positions.insert p.name i
  let unit : ParsedModule := {name := (Site.atPosition 1 1).token "", imports := #[], declarations := parsed}
  let pipeline ← Pipeline.checkUnits #[(path,unit)] env
  if !uncallable.isEmpty then
    for fn in pipeline.checked.functions do
      if let some callee := fn.calls.find? uncallable.contains then
        failAt path fn.decl.name.toSite "S_SIGNATURE" s!"{callee}: this call needs a shared interface for its result frame"
  let units ← pipeline.lowerUnits layouts
  let mut out := decls
  for generated in units[0]!.2 do
    if let some i := generated.procedure.bind (fun p => positions[p.name]?) then
      out := out.modify i fun orig => {orig with body := generated.body.map ({· with file})}
    else out := out.push generated
  return out

end Vive.Surface
