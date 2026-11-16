-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Profiles.Counts
import Vive.Surface.Types

namespace Vive.Surface.Profiles

inductive Mode where
  | normal
  /-- The explicit control profile can receive experimental readonly byte
      authority from a provider. Unqualified type declarations still shadow it. -/
  | control (providerBytes : Bool)
  deriving Inhabited, BEq

private def control (g : Graph) (providerBytes : Bool) : Except String Unit := do
  if !providerBytes then
    if let some (u,s) := g.site? (·.facts.subscript) then
      u.fail s "S_SYNTAX" "unexpected '[' outside the view profile"
  for u in g.units do
    for f in u.functions do
      if let some p := (u.roots "Bytes" f).find? (·.mode == .edit) then
        u.fail p.name.toSite "S_VIEW" "mutable bytes require the normal Source profile"
  if let some (u,s) := g.site? (·.facts.count) then
    u.fail s "S_UNSUPPORTED" "count iteration requires the normal checked Source profile"
  -- Imports resolve nominal type references before parameter modes. The raw
  -- provider byte experiment only binds unqualified standalone declarations.
  let linked := g.units.size > 1 || g.units.any (fun u => u.source.declarations.any
    (fun d => d.isPublic && (d.value matches .record _ | .resource _)))
  for u in g.units do
    for f in u.functions do
      for p in f.fn.params do
        if p.type.any (· matches .host _) then
          u.fail p.name.toSite "S_UNSUPPORTED" "host type references require the normal checked Source profile"
        let some (.named n) := p.type | continue
        if !u.declared.contains n.text && (n.text == "Words" || ((linked || !providerBytes) && n.text == "Bytes")) then
          if !linked && p.mode != .value then u.fail p.name.toSite "S_RESOURCE" "access modes require an opaque owner input"
          u.fail n.toSite "S_TYPE" s!"unknown type {n.text}"
      for (name,at_,literalEnds) in f.facts.windowCalls do
        if let some (_,target) := g.target? u name.text then
          if target.defined then u.fail at_ "S_VIEW" "window arguments to Surface helpers require a later profile"
          if literalEnds then u.fail at_ "S_VIEW" "byte window bounds require determined numeric domains"

/-- Admission at a file or package graph boundary uses original, resolved lexical
    modules. Private and unreachable declarations contribute the same authority as
    public ones. The import loader has already checked cycles and module identity. -/
def Graph.admit (graph : Graph) (mode : Mode := .normal) : Except String Nat := do
  if let .control providerBytes := mode then control graph providerBytes
  viewGraph graph
  counts graph
  viewRoots graph
  return ownerLimit graph

def admit (modules : Array (String × ParsedModule)) (mode : Mode := .normal) :=
  (Graph.ofModules modules).admit mode

def check (modules : Array (String × ParsedModule)) : Except String Unit :=
  discard <| admit modules

/-- Negative-bearing domains use the signed word carrier inside pure,
    copyable Source procedures. This check needs inferred private signatures. -/
def checkSigned (m : CheckedModule) (hasProvider : Bool) : Except String Unit := do
  unless m.types.domains.fold (fun hasSigned _ d => hasSigned || d.lower < 0) false do return
  let copyable := fun ty => m.types.isScalar ty || m.types.isRecord ty || m.types.isOutcome ty
  let nativeOnly := m.functions.any fun f =>
    !copyable f.result || f.params.any (fun (_,ty) => !copyable ty) ||
    match f.decl.value with
    | .function d => (d.body matches .provider .. | .signature | .operation ..)
    | _ => false
  if hasProvider || !m.types.hosts.isEmpty || !m.types.resources.isEmpty || nativeOnly then
    let (path,s) := m.functions[0]?.map (fun f => (f.path,f.decl.name.toSite)) |>.getD ("",(Site.atPosition 1 1))
    failAt path s "S_UNSUPPORTED" "signed domains require a pure copyable Source graph"

end Vive.Surface.Profiles
