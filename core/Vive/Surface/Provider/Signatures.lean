-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Carriers

namespace Vive.Surface.Provider

private def exitsOf (env : TypeEnv) (t : Ty) : Except String (Array Ty × Array Ty) := do
  let arms := env.alternatives t
  let some (_,ok) := arms.find? (·.1 == "Ok") | throw "Source result needs an Ok constructor"
  let some (_,err) := arms.find? (·.1 == "Err") | throw "Source result needs an Err constructor"
  unless arms.size == 2 do throw "a pair of Core exits requires exactly Ok and Err"
  return (ok,err)

/-- Record which physical inputs a Source take transfers. A view, an edit and a scalar
    reference all remain inputs on both exits. -/
private def ownerInputs (callee : String) (fs : Array Formal) (env : TypeEnv) (sig : FunctionType)
    (explicit : Bool) (carriers : Array (String × Core.Ty)) : Except String (CallPlan × Std.HashSet Nat) := do
  unless fs.all (!hasLoan ·) do throw s!"{callee}: ordinary owners cannot carry a loan dependency"
  let index := Inputs.of fs
  let params := sig.params.zip sig.modes
  let keepsOwner := params.any fun ((_,ty),mode) => env.isResource ty && mode != .take
  let mut ownerViews := #[]
  let mut wordViews := #[]
  let mut taken : Std.HashSet Nat := {}
  let mut args := #[]
  for ((name,t),mode) in params, (_,carrier) in carriers do
    if env.isResource t then
      let expected := if mode == .view then Core.Ty.ref carrier else carrier
      let (f,slot) ← index.owner callee name expected
      if mode == .view then ownerViews := ownerViews.push slot
      if mode == .take then taken := taken.insert slot
      else
        unless mode == .edit || mode == .view do
          throw s!"{callee}: declare view, edit or take for owner '{name}'"
        unless f.ok && f.err do
          throw s!"{callee}: view and edit require '{f.name}' on both exits"
      args := args.push (f.name,expected)
    else if let some (f,slot) := (if carrier == .word then index.wordReference? name else none) then
      unless explicit && mode == .value && f.ok && f.err && keepsOwner do
        throw s!"{callee}: copied '{name}' requires a retained reference and owner"
      args := args.push (name,f.ty)
      wordViews := wordViews.push slot
    else
      args := args.push (name,carrier)
      if carrier != .word then
        let some f := index.live[name]?.map Prod.fst <|> fs.find? (·.name == name)
          | throw s!"{callee}: missing borrowed input '{name}'"
        unless f.entry && f.ok && f.err && (!carrier.isHostBorrow || f.valueInput? == some true) do
          throw s!"{callee}: borrowed '{name}' must retain its declared access on both exits"
  let inputs ← index.bind callee args
  unless explicit || fs.all (fun f => !f.entry || f.ty != .word || (f.ok && f.err)) do
    throw s!"{callee}: scalar owner-operation inputs must be retained"
  return ({callee,formals := fs,inputs,ownerViews,wordViews},taken)

private def wrongCarrier (callee : String) (success : Bool) (t : Ty) (expected actual : Core.Ty) : String :=
  let exit := if success then "success" else "refusal"
  s!"{callee}: incorrect returned owner carrier. On {exit} Core returns '{actual.spelling}'. Surface '{t}' uses '{expected.spelling}'."

/-- A Source take can return its physical input. Collect surviving takes
    alongside fresh outputs, then project them in constructor-field order. -/
private def ownerEdge (env : TypeEnv) (owners : Owners) (sig : FunctionType) (plan : CallPlan)
    (taken : Std.HashSet Nat) (success : Bool) (ts : Array Ty) : Except String EdgePlan := do
  let callee := plan.callee
  let mut wordOuts := #[]
  let mut ownerOuts := #[]
  for (f,i) in plan.formals.zipIdx do
    unless (if success then f.ok else f.err) do continue
    if f.entry && !taken.contains i then continue
    if f.ty == .word then wordOuts := wordOuts.push i
    else ownerOuts := ownerOuts.push (i,f.ty)
  if wordOuts.isEmpty && ownerOuts.isEmpty then
    if let some value := singleton env ts then return {singleton := some value}
  if let #[(i,carrier)] := ownerOuts then
    if let #[resource] := ts.filter env.isResource then
      -- Opening an owner can also produce one unused status word. A pair
      -- of an owner and a singleton needs only the physical owner slot.
      let acquisition := success && ts.size == 1 && wordOuts.size ≤ 1 && !sig.params.any (env.isResource ·.2)
      let constant := if wordOuts.isEmpty then singleton env (ts.filter (!env.isResource ·)) else none
      if acquisition || constant.isSome then
        let expected ← physical env owners resource
        unless carrier == expected do throw (wrongCarrier callee success resource expected carrier)
        return {outputs := #[i], singleton := constant}
  unless wordOuts.size + ownerOuts.size == ts.size do
    let exit := if success then "success" else "refusal"
    throw s!"{callee}: {exit} payload count is {ts.size} in {sig.result} and {ownerOuts.size + wordOuts.size} in Core"
  let mut wi := 0
  let mut oi := 0
  let mut outputs := #[]
  for t in ts do
    let ty ← physical env owners t
    let slot ← if ty == .word then do
      let some slot := wordOuts[wi]? | throw s!"{callee}: missing word output"
      wi := wi+1
      pure slot
    else do
      let some (slot,carrier) := ownerOuts[oi]? | throw s!"{callee}: missing owner output"
      unless carrier == ty do throw (wrongCarrier callee success t ty carrier)
      oi := oi+1
      pure slot
    outputs := outputs.push slot
  return {outputs}

private def bindOwned (callee : String) (p : Procedure) (env : TypeEnv) (owners : Owners)
    (sig : FunctionType) (explicit : Bool) (carriers : Array (String × Core.Ty))
    (stored : Option StoredVariant := none) : Except String CallPlan := do
  let (plan,taken) ← ownerInputs callee p.formals.toArray env sig explicit carriers
  if stored.isSome then
    for (f,i) in plan.formals.zipIdx do
      if taken.contains i && (f.ok || f.err) then
        throw s!"{callee}: variant input '{f.name}' must be consumed on both exits"
    return {plan with stored}
  let (ok,err) ← exitsOf env sig.result
  let edge := ownerEdge env owners sig plan taken
  return {plan with ok := ← edge true ok, err := ← edge false err}

def bindSignature (c : Catalog) (env : TypeEnv) (owners : Owners) (path : String) (d : Decl)
    (fn : FunctionDecl) (sig : FunctionType) : Except String CallPlan := do
  let arms := env.alternatives sig.result
  let receivesOwner := sig.params.any (env.isResource ·.2)
  let owns := receivesOwner || arms.any (fun (_,ts) => ts.any env.isResource)
  let explicit := fn.body matches .provider ..
  if d.isPublic && !(explicit && owns) then
    failAt path d.name.toSite "S_LIBRARY" "Core providers are selected by private Source prototypes"
  let site := match fn.body with | .provider name _ => name | _ => d.name
  let (callee,p) ← located path site (c.target d fn.body)
  located path d.name do
    let args ← sig.params.mapM fun (n,t) => do
      let ty ← physical env owners t
      c.access.checkView ty
      pure (n,ty)
    if !c.access.outcomes && sig.params.any (fun (_,t) => t matches .view _ | .host _) then
      throw "structured word outcomes require the internal provider option"
    if let [{ty := .named nominal _, ..}] := p.formals.filter (!·.entry) then
      if (c.findNominal nominal).toOption.any (!·.alternatives.isEmpty) then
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
