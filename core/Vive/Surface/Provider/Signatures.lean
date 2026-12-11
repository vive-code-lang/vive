-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Carriers

namespace Vive.Surface.Provider

private def exitsOf (env : TypeEnv) (t : Ty) : Except String (Array Ty × Array Ty) := do
  let arms := env.alternatives t
  let some (_,ok) := arms.find? (·.1 == "Ok") | throw "Source result needs an Ok constructor"
  let some (_,err) := arms.find? (·.1 == "Err") | throw "Source result needs an Err constructor"
  unless arms.size == 2 do throw "a pair of Core exits requires exactly Ok and Err"
  return (ok,err)

/-- Match every owner to its typed Core input. A view requires a retained
    immutable reference. Edit retains the place and take accounts for any
    surviving input in the selected output projection. -/
private def bindOwned (callee : String) (p : Procedure) (env : TypeEnv)
    (owners : Owners) (sig : FunctionType) (explicit : Bool)
    (carriers : Array (String × Core.Ty)) (stored : Option StoredVariant := none) : Except String CallPlan := do
  let fs := p.formals.toArray
  unless fs.all (!hasLoan ·) do throw s!"{callee}: ordinary owners cannot carry a loan dependency"
  let mut ownerViews := #[]
  let mut wordViews := #[]
  let mut retained : Std.HashSet String := {}
  let mut args : Array (String × Core.Ty) := #[]
  for ((name,t),mode) in sig.params.zip sig.modes, (_,carrier) in carriers do
    if env.isResource t then
      let expected := if mode == .view then Core.Ty.ref carrier else carrier
      let candidates := fs.zipIdx.filter fun (f,_) => f.entry && f.ty == expected
      let some (f,index) := if candidates.size == 1 then candidates[0]? else candidates.find? (·.1.name == name)
        | throw s!"{callee}: expected an unambiguous incoming {expected.spelling} for '{name}'"
      if mode == .view then ownerViews := ownerViews.push index
      if mode != .take then
        unless (mode == .edit || mode == .view) && f.ok && f.err do throw s!"{callee}: inconsistent owner access"
        retained := retained.insert f.name
      args := args.push (f.name,expected)
    else if let some (f,idx) := fs.zipIdx.find? (fun (f,_) =>
        carrier == .word && f.entry && f.name == name && f.ty == .ref .word) then
      unless explicit && mode == .value && f.ok && f.err &&
          (sig.params.zip sig.modes).any (fun ((_,ty),access) => env.isResource ty && access != .take) do
        throw s!"{callee}: copied '{name}' requires a retained reference and owner"
      args := args.push (name,f.ty)
      wordViews := wordViews.push idx
      retained := retained.insert name
    else
      args := args.push (name,carrier)
      if carrier != .word then
        let some input := fs.find? (·.name == name) | throw s!"{callee}: missing borrowed input '{name}'"
        unless input.entry && input.ok && input.err && (!carrier.isHostBorrow || input.valueInput? == some true) do
          throw s!"{callee}: borrowed '{name}' must retain its declared access on both exits"
        retained := retained.insert name
  let indices ← matchInputs callee fs args
  unless explicit || fs.all (fun f => !f.entry || f.ty != .word || (f.ok && f.err)) do
    throw s!"{callee}: scalar owner-operation inputs must be retained"
  if let some result := stored then
    for f in fs do
      if f.entry && f.ty != .word && !retained.contains f.name && (f.ok || f.err) then
        throw s!"{callee}: variant input '{f.name}' must be consumed on both exits"
    return {callee, formals := fs, inputs := indices, ownerViews, wordViews, stored := some result}
  let (okTs,errTs) ← exitsOf env sig.result
  let oneEdge := fun (success : Bool) (ts : Array Ty) => do
    let on := fun (f : Formal) => if success then f.ok else f.err
    let wordOuts := fs.zipIdx.filterMap fun (f,i) => if !f.entry && on f && f.ty == .word then some i else none
    let ownerOuts := fs.zipIdx.filterMap fun (f,i) =>
      if f.ty != .word && on f && !retained.contains f.name then some i else none
    if !sig.params.any (env.isResource ·.2) && success && ts.size == 1 && ts.any env.isResource && ownerOuts.size == 1 && wordOuts.size ≤ 1 then
      let ty ← physical env owners ts[0]!
      unless (fs[ownerOuts[0]!]?).any (·.ty == ty) do throw s!"{callee}: incorrect returned owner carrier"
      pure ({outputs := ownerOuts} : EdgePlan)
    else if ownerOuts.size == 1 && wordOuts.isEmpty && ts.size == 2 &&
        (ts.filter env.isResource).size == 1 && (singleton env (ts.filter (!env.isResource ·))).isSome then
      let ty ← physical env owners (ts.filter env.isResource)[0]!
      unless (fs[ownerOuts[0]!]?).any (·.ty == ty) do throw s!"{callee}: incorrect returned owner carrier"
      pure ({outputs := ownerOuts, singleton := singleton env (ts.filter (!env.isResource ·))} : EdgePlan)
    else if ts.isEmpty && wordOuts.isEmpty && ownerOuts.isEmpty then pure ({} : EdgePlan)
    else if ts.size == 1 && wordOuts.isEmpty && ownerOuts.isEmpty && (singleton env ts).isSome then
      pure ({singleton := singleton env ts} : EdgePlan)
    else do
      unless wordOuts.size + ownerOuts.size == ts.size do throw s!"{callee}: wrong exit arity for {sig.result}"
      let mut wi := 0; let mut oi := 0; let mut outputs := #[]
      for t in ts do
        let ty ← physical env owners t
        let k ← if ty == .word then do
          let some k := wordOuts[wi]? | throw s!"{callee}: missing word output"
          wi := wi+1; pure k
        else do
          let some k := ownerOuts[oi]? | throw s!"{callee}: missing owner output"
          oi := oi+1; pure k
        unless (fs[k]?).any (·.ty == ty) do throw s!"{callee}: incorrect exit carrier for {t}"
        outputs := outputs.push k
      pure ({outputs} : EdgePlan)
  return {callee,formals := fs,inputs := indices,ownerViews,wordViews,ok := ← oneEdge true okTs,err := ← oneEdge false errTs}

def bindSignature (c : Catalog) (env : TypeEnv) (owners : Owners) (d : Decl)
    (fn : FunctionDecl) (sig : FunctionType) : Except String CallPlan := do
  let arms := env.alternatives sig.result
  let receivesOwner := sig.params.any (env.isResource ·.2)
  let owns := receivesOwner || arms.any (fun (_,ts) => ts.any env.isResource)
  let explicit := fn.body matches .provider ..
  if d.isPublic && !(explicit && owns) then
    throw "Core providers are selected by private Source prototypes"
  let (callee,p) ← c.target d fn.body
  let args ← sig.params.mapM fun (n,t) => do
    let ty ← physical env owners t
    c.access.checkView ty
    pure (n,ty)
  if !c.access.outcomes && sig.params.any (fun (_,t) => t matches .view _ | .host _) then
    throw "structured word outcomes require the internal provider option"
  if let [{ty := .named nominal _, ..}] := p.formals.filter (!·.entry) then
    if (c.nominals[nominal]?).any (!·.alternatives.isEmpty) then
      let actualArms ← arms.mapM fun (k,ts) => do pure (k,← ts.mapM (physical env owners))
      if receivesOwner then
        return ← bindOwned callee p env owners sig explicit args (some (← storedVariant c p actualArms))
      return ← bindSelected c callee p args (.variant actualArms)
  if owns then return ← bindOwned callee p env owners sig explicit args
  let (ok,err) ← exitsOf env sig.result
  unless (ok ++ err).all env.isScalar do throw "provider outputs require scalar payloads"
  if !(sig.result matches .result ..) && !c.access.outcomes then throw "structured word outcomes require the internal provider option"
  let shape := if sig.result matches .result .. then
    ResultShape.single (singleton env ok) (singleton env err)
    else .words ok.size err.size
  bindSelected c callee p args shape

end Vive.Surface.Provider
