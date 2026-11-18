-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Declaration
import Vive.Surface.Frame.CallScope
import Vive.Surface.Elaboration
import Vive.Surface.Body
import Vive.Surface.Concurrency.Admission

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

private def externalFrame (p : Source.Procedure) : Option (FunctionType × ProcedureLayout) := do
  let fs := p.frame.formals
  guard (Frame.isValueFrame p.frame fs)
  let mut params := #[]
  let mut modes := #[]
  let mut inputs := #[]
  for f in fs.dropLast do
    let (ty,mode) ← physicalType f.type
    params := params.push (f.name,ty)
    modes := modes.push mode
    inputs := inputs.push #[f.name]
  return (⟨params,.named "Word",modes,#[]⟩,
    {name := p.name,frame := p.frame,inputs,outputs := #[fs.getLast!.name],checkedInputs := true})

private def adapt (path : String) (p : Source.Procedure) (dest : Option String) (site : Site)
    : Except String (Decl × FunctionType × ProcedureLayout) := do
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
  let mut kinds := #[]
  let mut modes := #[]
  for f in fs do
    unless f.live do continue
    unless validName f.name do failAt path site "S_SYNTAX" s!"invalid Surface parameter name {f.name}"
    let some (ty,mode) := physicalType f.type | failAt path site "S_SIGNATURE" s!"unsupported Surface parameter {f.name}"
    params := params.push {name := site.token f.name,mode,type := some (surfaceTypeRef site ty)}
    inputs := inputs.push #[f.name]
    kinds := kinds.push (f.name,ty)
    modes := modes.push mode
  let fn : FunctionDecl := {params, result := some (surfaceTypeRef site (.named "Word")), body := .statements #[]}
  return ({name := site.token p.name,isPublic := false,value := .function fn},⟨kinds,.named "Word",modes,#[]⟩,{name := p.name,frame := p.frame,inputs,outputs := #[result],checkedInputs := true})

private structure LoweredFrame where
  index : Nat
  calls : Elaboration.CallSite
  pattern : Option CheckedFunction
  body : CompiledBody

/-- A Core frame supplies the parameter/return contracts of a normal Surface
    function. Resolve signatures once, then check and lower each independent body. -/
def lowerFramedBodies (path : String) (file : Option String) (decls : Array Source.Declaration)
    (bodies : Array (Nat × Option String × Nat × String)) (imports : Frame.Callables := {}) : Except String (Array Source.Declaration) := do
  let mut env : TypeEnv := {domains := ({} : Std.HashMap String NumericDomain).insert "Word" ⟨0,wordMax⟩}
  let mut layouts : Std.HashMap String ProcedureLayout := {}
  let mut pending := #[]
  let mut headers := #[]
  let mut uncallable : Std.HashSet String := {}
  let mut next := 0
  for i in [:decls.size] do
    let some p := decls[i]!.procedure | continue
    if let some (index,dest,line,source) := bodies[next]? then
      if index == i then
        next := next+1
        let (decl,sig,layout) ← adapt path p dest (Site.atPosition line 1)
        headers := headers.push decl
        pending := pending.push (i,decl,layout,line,source)
        if !Frame.isValueFrame p.frame p.frame.formals then uncallable := uncallable.insert p.name
        env := {env with signatures := env.signatures.insert p.name sig}
        layouts := layouts.insert p.name layout
        continue
    if let some (sig,layout) := externalFrame p then
      env := {env with signatures := env.signatures.insert p.name sig}
      layouts := layouts.insert p.name layout
    else uncallable := uncallable.insert p.name
  -- Only materialize value layouts the bodies actually reference. Without
  -- imports each worker can keep parsing, checking and lowering together.
  let mut parsed : Std.HashMap Nat (Array Stmt) := {}
  if !imports.shared.isEmpty then
    let declarations ← orderedMap pending fun (i,_,_,line,source) => do
      return (i,← parseBody path source line true)
    for (i,body,names) in declarations do
      parsed := parsed.insert i body
      for n in names do
        if layouts.contains n || uncallable.contains n then continue
        let some target := imports.find? n | continue
        if let some (sig,layout) := externalFrame ⟨n,target.frame,false⟩ then
          env := {env with signatures := env.signatures.insert n sig}
          layouts := layouts.insert n layout
  let checker ← Elaboration.prepareBodies path headers env
  let results ← orderedMap pending fun (i,decl,layout,line,source) => do
    let body ← match parsed[i]? with
      | some body => pure body
      | none => Prod.fst <$> parseBody path source line
    let fn ← checker.check path decl body
    -- Every physical return is a word. A task parent must return a Result.
    if !fn.effects.isEmpty then Concurrency.validate {types := env,functions := #[fn]}
    if let some callee := fn.calls.find? uncallable.contains then
      failAt path fn.decl.name.toSite "S_SIGNATURE" s!"{callee}: this call needs a shared interface for its result frame"
    let pattern := if fn.hasPattern then some fn else none
    let generated ← compileBody path env fn layout layouts
    return (⟨i,.ofFunction fn,pattern,generated⟩ : LoweredFrame)
  if results.any (!·.calls.calls.isEmpty) then
    Elaboration.validateCalls (results.map (·.calls))
  let mut out := decls
  let mut patternCost := 0
  for frame in results do
    if let some fn := frame.pattern then patternCost ← Elaboration.chargePatterns env fn patternCost
    let lines := frame.body.lines
    out := out.modify frame.index fun orig => {orig with body := if file.isSome then lines else lines.map ({· with file})}
    out := out ++ frame.body.helpers
  return out

end Vive.Surface
