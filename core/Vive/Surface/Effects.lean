-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface.Effects

/-- The parser distinguishes an explicit empty annotation from an inferred private
    signature. Both are meaningful even when the inferred set is empty. -/
private def annotation (f : CheckedFunction) : Option (Array Token) :=
  match f.decl.value with
  | .function d => d.effects
  | _ => none

/-- Compute required spawn authority by reachability from the declarations and
    intrinsic tasks that introduce it. Each affected call edge is visited once. -/
def check (m : CheckedModule) (publicNames : Std.HashSet String := {}) : Except String CheckedModule := do
  let mut required : Std.HashSet String := {}
  let mut pending : Array String := #[]
  for (name, signature) in m.types.signatures do
    if signature.effects.contains "spawn" then
      required := required.insert name
      pending := pending.push name
  for f in m.functions do
    let n := f.decl.name.text
    if (f.effects.contains "spawn" || (annotation f).any (·.any (·.text == "spawn"))) && !required.contains n then
      required := required.insert n
      pending := pending.push n
  if pending.isEmpty then return m
  let mut callers : Std.HashMap String (Array String) := {}
  for f in m.functions do
    for called in f.calls do
      callers := callers.alter called (fun uses => some ((uses.getD #[]).push f.decl.name.text))
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    for caller in callers.getD n #[] do
      unless required.contains caller do
        required := required.insert caller
        pending := pending.push caller
  let mut signatures := m.types.signatures
  let mut functions := #[]
  for f in m.functions do
    let name := f.decl.name.text
    let declaration := annotation f
    unless required.contains name do
      functions := functions.push f
      continue
    if (f.decl.isPublic || publicNames.contains name || declaration.isSome) &&
        !declaration.any (·.any (·.text == "spawn")) then
      failAt f.path f.decl.name.toSite "S_EFFECT" "function requires explicit spawn authority"
    let effects := #["spawn"]
    functions := functions.push {f with effects}
    signatures := signatures.modify name (fun s => {s with effects})
  return {m with functions, types := {m.types with signatures}}

end Vive.Surface.Effects
