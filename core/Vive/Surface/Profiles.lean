-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Profiles.Facts
import Vive.Surface.Types

namespace Vive.Surface.Profiles

inductive Mode where
  | normal
  /-- The explicit control profile can receive experimental readonly byte
      authority from a provider. Unqualified type declarations still shadow it. -/
  | control (providerBytes : Bool)
  deriving Inhabited, BEq

private def ModuleFacts.view? (u : ModuleFacts) (p : ParamDecl) : Option ViewKind := do
  let some (.named n) := p.type | none
  if u.declared.contains n.text then none
  Intrinsic.view? n.text

private def control (g : Graph) (providerBytes : Bool) : Except String Unit := do
  if !providerBytes then
    if let some (u,s) := g.site? (·.facts.subscript) then
      u.fail s "S_SYNTAX" "unexpected '[' outside the view profile"
  for u in g.units do
    for f in u.functions do
      if let some p := f.fn.params.find? (fun p => p.mode == .edit && u.view? p == some .bytes) then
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
        let kind := u.view? p
        if kind == some .words || ((linked || !providerBytes) && kind == some .bytes) then
          if !linked && p.mode != .value then u.fail p.name.toSite "S_RESOURCE" "access modes require an opaque owner input"
          u.fail n.toSite "S_TYPE" s!"unknown type {n.text}"
      for (name,at_,literalEnds) in f.facts.windowCalls do
        if let some (_,target) := g.target? u name.text then
          if target.defined then u.fail at_ "S_VIEW" "window arguments to Surface helpers require a later profile"
          if literalEnds then u.fail at_ "S_VIEW" "byte window bounds require determined numeric domains"

/-- Normal mode checks capabilities against the resolved parameter types in
    elaboration. The explicit experimental control retains its lexical subset. -/
def Graph.admit (graph : Graph) (mode : Mode := .normal) : Except String Unit := do
  if let .control providerBytes := mode then control graph providerBytes

end Vive.Surface.Profiles
