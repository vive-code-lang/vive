-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface.Resolve

def renameParameter (path : String) (parents : Std.HashMap String Token) (name : Token) (p : ParamDecl) :
    Except String ParamDecl := do
  let origin ← p.origin.mapM fun t => do
    let some parent := parents[t.text]? | failAt path t.toSite "S_RESOURCE" s!"unknown parent '{t.text}' in shared signature"
    return parent
  return {p with name, origin}

/-- The caller checks the arity. Parent references follow the same positional
    substitution as the formal names, including a simultaneous swap. -/
def renameParameters (path : String) (params : Array ParamDecl) (names : Array Token) : Except String (Array ParamDecl) :=
  let parents := Std.HashMap.ofList ((params.map (·.name.text)).zip names).toList
  (names.zip params).mapM fun (name,p) => renameParameter path parents name p

/-- A package alias binds the labels in its callee's shared header.
    A paired implementation can use different local parameter names. -/
inductive ForwardPolicy where
  | derived
  | shared (signatures : Std.HashMap String FunctionType)

def ForwardPolicy.effects (p : ForwardPolicy) (alias callee : FunctionDecl) : Option (Array Token) :=
  match p with
  | .derived => callee.effects
  | .shared _ => alias.effects <|> callee.effects

def ForwardPolicy.parameters (p : ForwardPolicy) (path : String) (target : Token) (params : Array ParamDecl) :
    Except String (Array ParamDecl) := do
  let .shared signatures := p | return params
  let some sig := signatures[target.text]? | return params
  if sig.params.size != params.size then
    failAt path target.toSite "S_SIGNATURE" "forwarding target arity differs from its shared contract"
  let pairs := params.zip sig.params
  if pairs.all (fun (localParam,decl) => localParam.name.text == decl.1) then return params
  let labels := pairs.map fun (localParam,decl) => {localParam.name with text := decl.1}
  renameParameters path params labels

end Vive.Surface.Resolve
