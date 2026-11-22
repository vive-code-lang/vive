-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Profiles.Facts

namespace Vive.Surface.Profiles

/-- An external function is a provider binding or a bare signature prototype. -/
private def FunctionFacts.external (f : FunctionFacts) : Bool :=
  f.fn.body matches .provider .. | .signature

/-- The entry module is the one no other module imports. -/
private def Graph.root? (g : Graph) : Option ModuleFacts := Id.run do
  let imported := g.units.foldl (fun names u => u.source.imports.foldl
      (fun a i => a.insert i.path.text) names) ({} : Std.HashSet String)
  let roots := (g.units.filter (!imported.contains ·.source.name.text)).toList
  match roots with | [top] => some top | _ => none

/-- Check that a unit has no forwarding or operation function bodies,
    and no record, resource, or projection declarations. -/
private def noForwardingOrOperations (u : ModuleFacts) : Bool :=
  u.functions.all fun f => match f.fn.body with
    | .forwarding .. => false
    | .operation .. => false
    | _ => true
  && !u.source.declarations.any fun d =>
    match d.value with
    | .record _ => true
    | .resource _ => true
    | .projection .. => true
    | .sum vs => vs.any (fun (_, fields) => fields.any (· matches .host _))
    | _ => false

/-- A complete entry-rooted acyclic byte graph may contain exactly one
    import-free provider-owning library. Every external function in it is a
    private, explicitly typed, nongeneric, effect-free prototype with at
    least one builtin Bytes root in view mode (every other parameter a value
    scalar). Every other function in the graph is an ordinary Source statement
    body. The library and the entry each expose a public defined function
    with an incoming builtin Bytes root. There is no Words alternative in
    this profile. -/
private def byteProviderLeafDAG (g : Graph) : Bool := Id.run do
  if !g.units.all noForwardingOrOperations then return false
  let leaves := g.units.filter fun u =>
    u.functions.any fun f => f.external &&
      (match f.fn.body with | .signature => true | _ => false)
  if leaves.size != 1 then return false
  let leaf := leaves[0]!
  unless leaf.source.imports.isEmpty do return false
  for u in g.units do
    for f in u.functions do
      if u.path == leaf.path && f.external then
        match f.fn.body with
        | .signature => pure ()
        | _ => return false
        unless !f.decl.isPublic do return false
        unless f.fn.typeParameters.isEmpty do return false
        unless f.fn.effects.isNone do return false
        unless f.fn.params.all (·.type.isSome) do return false
        unless f.fn.result.isSome do return false
        let roots := leaf.roots "Bytes" f
        if roots.isEmpty then return false
        for p in f.fn.params do
          let isBytesRoot := roots.any (·.name.text == p.name.text)
          if isBytesRoot then
            unless p.mode == .view do return false
          else
            unless p.mode == .value do return false
      else
        unless f.defined do return false
  unless leaf.functions.any fun f => f.defined && f.decl.isPublic &&
      !(leaf.roots "Bytes" f).isEmpty do return false
  let some top := g.root? | return false
  unless top.functions.any fun f => f.defined && f.decl.isPublic &&
      !(top.roots "Bytes" f).isEmpty do return false
  return true

/-- A complete entry-rooted acyclic Words graph may contain exactly one
    import-free provider-owning library. Every external function in it is a
    private, explicitly typed, nongeneric, effect-free prototype with exactly
    one readonly builtin Words root (every other parameter a value scalar).
    Every other function in the graph is an ordinary Source statement body.
    The library and the entry each expose a public defined function with an
    incoming builtin Words root. -/
private def wordProviderLeafDAG (g : Graph) : Bool := Id.run do
  if !g.units.all noForwardingOrOperations then return false
  let leaves := g.units.filter fun u =>
    u.functions.any fun f => f.external &&
      (match f.fn.body with | .signature => true | _ => false)
  if leaves.size != 1 then return false
  let leaf := leaves[0]!
  unless leaf.source.imports.isEmpty do return false
  for u in g.units do
    for f in u.functions do
      if u.path == leaf.path && f.external then
        match f.fn.body with
        | .signature => pure ()
        | _ => return false
        unless !f.decl.isPublic do return false
        unless f.fn.typeParameters.isEmpty do return false
        unless f.fn.effects.isNone do return false
        unless f.fn.params.all (·.type.isSome) do return false
        unless f.fn.result.isSome do return false
        let roots := leaf.roots "Words" f
        if roots.size != 1 then return false
        for p in f.fn.params do
          let isWordsRoot := roots.any (·.name.text == p.name.text)
          if isWordsRoot then
            unless p.mode == .view do return false
          else
            unless p.mode == .value do return false
      else
        unless f.defined do return false
  unless leaf.functions.any fun f => f.defined && f.decl.isPublic &&
      !(leaf.roots "Words" f).isEmpty do return false
  let some top := g.root? | return false
  unless top.functions.any fun f => f.defined && f.decl.isPublic &&
      !(top.roots "Words" f).isEmpty do return false
  return true

/-- The provider-leaf profile check for the given builtin kind. Returns
    an error message when a provider-carrying graph fails the leaf profile,
    and Ok when the graph either qualifies as a leaf or carries no provider
    prototypes. -/
def providerLeafCheck (g : Graph) (kind : String) : Except String Unit := do
  -- Only require the leaf profile for graphs that aren't fully all-Source:
  -- frozen packet graphs with ordinary Source bodies and non-provider
  -- signatures don't need the leaf authority.
  let allSource := g.units.all fun u => u.functions.all fun f => f.defined
  if allSource then return
  -- The leaf profile applies when a unit carries a private prototype with
  -- an actual Bytes/Words root (a provider binding), not just any
  -- signature declaration.
  let hasPrototypes := g.units.any (fun u => u.functions.any fun f =>
    f.external && !f.decl.isPublic && !(u.roots kind f).isEmpty)
  if !hasPrototypes then return
  let qualified := match kind with
    | "Bytes" => byteProviderLeafDAG g
    | "Words" => wordProviderLeafDAG g
    | _ => false
  unless qualified do
    let mut site : Option (ModuleFacts × Site) := none
    for u in g.units do
      for f in u.functions do
        if !(u.roots kind f).isEmpty && site.isNone then
          site := some (u, f.decl.name.toSite)
    match site with
    | some (wu,s) => wu.fail s "S_VIEW" s!"provider-backed {kind} modules require rooted Source authority and one private readonly provider leaf"
    | none => pure ()

end Vive.Surface.Profiles
