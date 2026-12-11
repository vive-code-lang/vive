-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Carriers

namespace Vive.Surface.Provider

/-- Fresh slots and surviving takes, in declaration order within each
    carrier class. Borrowed or edited inputs never become results. -/
def splitSlots (formals : Array Formal) (taken : Std.HashSet Nat) (success : Bool) :
    List Nat × List (Formal × Nat) :=
  formals.zipIdx.foldr (fun row (words,held) =>
    let (f,i) := row
    if !outputOn f success (taken.contains i) then (words,held)
    else if f.ty == .word then (i::words,held)
    else (words,row::held)) ([],[])

private def wrongCarrier (callee : String) (success : Bool) (t : Ty) (expected actual : Core.Ty) : String :=
  let exit := if success then "success" else "refusal"
  s!"{callee}: incorrect returned owner carrier. On {exit} Core returns '{actual.spelling}'. Surface '{t}' uses '{expected.spelling}'."

/-- A surviving take can look like a missing word when a prototype
    expects a scalar. Report the first owner the exit cannot match. -/
private def shapeError (env : TypeEnv) (callee : String) (success : Bool)
    (fields : List Ty) (held : List (Formal × Nat)) (fallback : String) : String := Id.run do
  let expected := fields.filter (!env.isScalar ·)
  let tag := if success then "Ok" else "Err"
  if let some (f,_) := held[expected.length]? then
    let source := if f.entry then "taken input" else "fresh output"
    return s!"{callee}: {tag} has no owner field for Core {source} '{f.name}' of type '{f.ty.spelling}'"
  if let some t := expected[held.length]? then
    return s!"{callee}: {tag} needs an owner of type '{t}'. Only a fresh output or a returned take can supply it."
  return s!"{callee}: {fallback}"

/-- Consume the next word or owner in the order requested by the constructor. -/
def assignSlots (env : TypeEnv) (owners : Owners) (callee : String) (success : Bool) :
    List Ty → List Nat → List (Formal × Nat) → Array Nat → Except String (Array Nat)
  | [],_,_,slots => .ok slots
  | t::ts,words,held,slots => do
    let ty ← physical env owners t
    if ty == .word then
      match words with
      | [] => throw (shapeError env callee success (t::ts) held "missing word output")
      | slot::rest => assignSlots env owners callee success ts rest held (slots.push slot)
    else
      match held with
      | [] => throw (shapeError env callee success (t::ts) [] "missing owner output")
      | (formal,slot)::rest =>
        if formal.ty == ty then assignSlots env owners callee success ts words rest (slots.push slot)
        else throw (wrongCarrier callee success t ty formal.ty)

/-- A Source take can return its physical input. Collect surviving takes
    alongside fresh outputs, then project them in constructor-field order. -/
def ownerEdge (env : TypeEnv) (owners : Owners) (sig : FunctionType) (plan : CallPlan)
    (taken : Std.HashSet Nat) (success : Bool) (ts : Array Ty) : Except String EdgePlan := do
  let callee := plan.callee
  let (wordOuts,ownerOuts) := splitSlots plan.formals taken success
  if wordOuts.isEmpty && ownerOuts.isEmpty then
    if let some value := singleton env ts then return {singleton := some value}
  if let [(formal,i)] := ownerOuts then
    if let [resource] := (ts.filter env.isResource).toList then
      -- Opening an owner can also produce one unused status word. A pair
      -- of an owner and a singleton needs only the physical owner slot.
      let acquisition := success && ts.size == 1 && wordOuts.length ≤ 1 && !sig.params.any (env.isResource ·.2)
      let constant := if wordOuts.isEmpty then singleton env (ts.filter (!env.isResource ·)) else none
      if acquisition || constant.isSome then
        let expected ← physical env owners resource
        unless formal.ty == expected do throw (wrongCarrier callee success resource expected formal.ty)
        return {outputs := #[i], singleton := constant}
  unless wordOuts.length + ownerOuts.length == ts.size do
    let exit := if success then "success" else "refusal"
    let count := s!"{exit} payload count is {ts.size} in {sig.result} and {ownerOuts.length + wordOuts.length} in Core"
    throw (shapeError env callee success ts.toList ownerOuts count)
  return {outputs := ← assignSlots env owners callee success ts.toList wordOuts ownerOuts #[]}

end Vive.Surface.Provider
