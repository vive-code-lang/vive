-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types
import Vive.Analysis.Reachable.Fold

namespace Vive.Surface.Effects

/-- The parser distinguishes an explicit empty annotation from an inferred private
    signature. Both are meaningful even when the inferred set is empty. -/
def annotation (f : CheckedFunction) : Option (Array Token) :=
  match f.decl.value with
  | .function d => d.effects
  | _ => none

def declaresSpawn (f : CheckedFunction) : Bool :=
  (annotation f).any (·.any (·.text == "spawn"))

/-- In a package the callable declaration sets the bound at call sites.
    An explicit bound on its implementation also constrains that body. -/
def implementationForbidsSpawn (f : CheckedFunction) : Bool :=
  match f.decl.value with
  | .function d => d.implementationEffects.any fun ts => !ts.any (·.text == "spawn")
  | _ => false

def bodyNeedsSpawn (required : Std.HashSet String) (f : CheckedFunction) : Bool :=
  f.effects.contains "spawn" || f.calls.any required.contains

def roots (m : CheckedModule) : List String :=
  let signatures := m.types.signatures.fold (fun ns n s =>
    if s.effects.contains "spawn" then n :: ns else ns) []
  m.functions.foldl (fun ns f =>
    if f.effects.contains "spawn" || declaresSpawn f then f.decl.name.text :: ns else ns) signatures

/-- Index callers by the callee whose authority they inherit. -/
def callers (functions : Array CheckedFunction) : Std.HashMap String (List String) :=
  functions.foldl (fun index f =>
    f.calls.foldl (fun index callee => index.alter callee (fun ns =>
      some (f.decl.name.text :: ns.getD []))) index) {}

def infer (m : CheckedModule) : Except String (List String) :=
  let start := roots m
  if start.isEmpty then .ok [] else
    let index := callers m.functions
    Analysis.Reachable.reachableFromRoots start fun n => .ok (index.getD n [])

def publish (required publicNames : Std.HashSet String)
    (out : Array CheckedFunction × Std.HashMap String FunctionType) (f : CheckedFunction) :
    Except String (Array CheckedFunction × Std.HashMap String FunctionType) := do
  let name := f.decl.name.text
  unless required.contains name do return (out.1.push f, out.2)
  if ((f.decl.isPublic || publicNames.contains name || (annotation f).isSome) && !declaresSpawn f) ||
      (implementationForbidsSpawn f && bodyNeedsSpawn required f) then
    failAt f.path f.decl.name.toSite "S_EFFECT" "function requires explicit spawn authority"
  let effects := #["spawn"]
  return (out.1.push {f with effects}, out.2.modify name (fun s => {s with effects}))

/-- Infer spawn authority through the call graph, then check explicit and
    public bounds in declaration order. An imported public name retains its
    bound when linking gives it a private physical name. -/
def check (m : CheckedModule) (publicNames : Std.HashSet String := {}) : Except String CheckedModule := do
  let names ← infer m
  if names.isEmpty then return m
  let (functions, signatures) ← m.functions.foldlM (publish (.ofList names) publicNames) (#[], m.types.signatures)
  return {m with functions, types := {m.types with signatures}}

end Vive.Surface.Effects
