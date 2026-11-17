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

/-- Register names before interpreting fields so lexical shadowing and forward
    declarations work identically for a file and for a linked source set. -/
def environment (sources : Array (String × ParsedModule)) (imports : TypeEnv := {}) : Except String TypeEnv := do
  let mut env := imports
  for (_,m) in sources do
    for d in m.declarations do
      let n := d.name.text
      match d.value with
      | .domain low high => env := {env with domains := env.domains.insert n ⟨low,high⟩}
      | .resource t => env := {env with resources := env.resources.insert n (t.map (·.text))}
      | .record _ => env := {env with records := env.records.insert n #[]}
      | .sum _ => env := {env with sums := env.sums.insert n #[]}
      | _ => pure ()
  for (path,m) in sources do
    for d in m.declarations do
      if d.value matches .function {body := .framed ..,..} then
        if let some bound := env.domains["Word"]? then
          unless bound.lower == 0 && bound.upper == UInt64.size-1 do
            failAt path d.name.toSite "S_SIGNATURE" "a physical Word spans the full unsigned word domain"
        else env := {env with domains := env.domains.insert "Word" ⟨0,UInt64.size-1⟩}
        if env.declared "Bytes" || env.declared "Words" then
          failAt path d.name.toSite "S_SIGNATURE" "physical view names must refer to built-in views"
    for d in m.declarations do
      let n := d.name.text
      match d.value with
      | .record fs => env := {env with records := env.records.insert n (fs.map fun (f,r) => (f.text,env.resolve r))}
      | .sum arms => env := {env with sums := env.sums.insert n (arms.map fun (t,fs) => (t.text,fs.map env.resolve))}
      | .function f =>
        -- Parsing a scoped binder is not permission to erase it to a domain or
        -- enter the existing monomorphic signature/provider/lowering pipeline.
        if let some binder := f.typeParameters[0]? then
          failAt path binder.toSite "S_UNSUPPORTED" "numeric template instantiation is not implemented"
        if let some result := f.result then
          validateType env path d.name.toSite (env.resolve result)
          for p in f.params do
            if let some declared := p.type then validateType env path p.name.toSite (paramType env declared p.mode)
          let complete := f.params.filterMap (fun p => p.type.map fun ty => (p.name.text,paramType env ty p.mode))
          if complete.size == f.params.size then
            env := {env with signatures := env.signatures.insert n ⟨complete,env.resolve result,f.params.map (·.mode),(f.effects.getD #[]).map (·.text)⟩}
          else if d.isPublic || (f.body matches .signature | .provider ..) then
            failAt path d.name.toSite "S_SIGNATURE" "public and provider parameters require explicit contracts"
      | _ => pure ()
  return {env with recordWidths := ← Layout.validate sources env}

end Vive.Surface.Elaboration
