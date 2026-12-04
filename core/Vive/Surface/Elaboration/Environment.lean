-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Solver
import Vive.Surface.Layout

namespace Vive.Surface.Elaboration

def paramType (env : TypeEnv) (t : TypeRef) (mode : ParamMode) : Ty :=
  match env.resolve t,mode with | .view .bytes,.edit => .view .mutableBytes | ty,_ => ty

def validateType (env : TypeEnv) (path : String) (s : Site) : Ty → Except String Unit
  | .named n => do
    if n != "Bool" && !env.declared n then failAt path s "S_TYPE" s!"unknown type {n}"
  | .result ok err => do validateType env path s ok; validateType env path s err
  | _ => pure ()

namespace Environment

def declare (env : TypeEnv) (d : Decl) : TypeEnv :=
  let n := d.name.text
  match d.value with
  | .domain low high => {env with domains := env.domains.insert n ⟨low,high⟩}
  | .resource t => {env with resources := env.resources.insert n (t.map (·.text))}
  | .record _ => {env with records := env.records.insert n #[]}
  | .sum _ => {env with sums := env.sums.insert n #[]}
  | _ => env

def admitFrame (path : String) (env : TypeEnv) (d : Decl) : Except String TypeEnv := do
  let .function {body := .framed .., result := some (.named result),..} := d.value | return env
  let mut env := env
  if let some bound := env.domains[result.text]? then
    unless bound.lower == 0 && bound.upper == UInt64.size-1 do
      failAt path d.name.toSite "S_SIGNATURE" "a physical Word spans the full unsigned word domain"
  else env := {env with domains := env.domains.insert "Word" ⟨0,UInt64.size-1⟩}
  if env.declared "Bytes" || env.declared "Words" then
    failAt path d.name.toSite "S_SIGNATURE" "physical view names must refer to built-in views"
  return env

def register (path : String) (env : TypeEnv) (d : Decl) : Except String TypeEnv := do
  let n := d.name.text
  match d.value with
  | .record fs => return {env with records := env.records.insert n (fs.map fun (f,r) => (f.text,env.resolve r))}
  | .sum arms => return {env with sums := env.sums.insert n (arms.map fun (t,fs) => (t.text,fs.map env.resolve))}
  | .function f =>
    -- Scoped schemes have no ground signature until each call is closed.
    if !f.typeParameters.isEmpty then return env
    let some result := f.result | return env
    validateType env path d.name.toSite (env.resolve result)
    for p in f.params do
      if let some declared := p.type then validateType env path p.name.toSite (paramType env declared p.mode)
    let complete := f.params.filterMap (fun p => p.type.map fun ty => (p.name.text,paramType env ty p.mode))
    if complete.size == f.params.size then
      let sig : FunctionType := ⟨complete,env.resolve result,f.params.map (·.mode),(f.effects.getD #[]).map (·.text)⟩
      return {env with signatures := env.signatures.insert n sig}
    if d.isPublic || (f.body matches .signature | .provider ..) then
      failAt path d.name.toSite "S_SIGNATURE" "public and provider parameters require explicit contracts"
    return env
  | _ => return env

def prepare (env : TypeEnv) (src : String × ParsedModule) : Except String TypeEnv := do
  let (path,u) := src
  let physical ← u.declarations.foldlM (admitFrame path) env
  u.declarations.foldlM (register path) physical

end Environment

/-- Register names before interpreting fields so lexical shadowing and forward
    declarations work identically for a file and for a linked source set. -/
def environment (sources : Array (String × ParsedModule)) (imports : TypeEnv := {}) : Except String TypeEnv := do
  let env := sources.foldl (fun e u => u.2.declarations.foldl Environment.declare e) imports
  Layout.validate sources (← sources.foldlM Environment.prepare env)

end Vive.Surface.Elaboration
