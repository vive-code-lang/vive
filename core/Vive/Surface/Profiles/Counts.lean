-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Profiles.Views

namespace Vive.Surface.Profiles

private def ownerOf (g : Graph) (u : ModuleFacts) (name : String) : Option (String × String) := do
  let (m,n) ← match name.splitOn "." with
    | [localName] => some (u,localName)
    | [qualifier,localName] => do pure (← g.lookup (← u.forwards[qualifier]?),localName)
    | _ => none
  guard (m.resources.any (·.1.name.text == n))
  return (m.source.name.text,n)

private def mentionsOwner (g : Graph) (u : ModuleFacts) (t : TypeRef) :=
  mentionsType t fun n => (ownerOf g u n).isSome

private def acquisition (g : Graph) (u : ModuleFacts) (f : FunctionFacts) : Bool := Id.run do
  let some (.result ok err) := f.fn.result | return false
  return f.external && (ownerOf g u ok.text).isSome && (ownerOf g u err.text).isNone

/-- Only preliminary syntax: actual stored-provider authority, original taking
    duty and call-site eligibility are checked later by Ownership. -/
private def localTransitionSums (g : Graph) (u : ModuleFacts) : Bool := Id.run do
  unless !u.resources.isEmpty do return false
  let scalar := fun (t : TypeRef) => match t with
    | .named name => name.text == "Bool" || u.source.declarations.any (fun d =>
        d.name.text == name.text && (d.value matches .domain ..))
    | _ => false
  for d in u.source.declarations do
    let .sum arms := d.value | continue
    unless arms.any (fun (_,fields) => fields.any (mentionsOwner g u)) do continue
    unless !d.isPublic && !arms.isEmpty && arms.all (fun (_,fields) =>
        fields.size ≤ 2 && (fields[0]?.any fun t => match t with
          | .named name => u.resources.any (fun (resource,_) => name.text == resource.name.text)
          | _ => false) && (fields.extract 1 fields.size).all scalar) do return false
  return true

private def opaqueOwners (g : Graph) (at_ : ModuleFacts × Site) : Except String Unit := do
  let (entry,s) := at_
  for group in g.units do
    for (d,last) in group.resources do
      unless d.isPublic do entry.fail s "S_RESOURCE" "count modules require opaque public resource families"
      let some finish := last.bind fun t => group.function? t.text
        | entry.fail s "S_RESOURCE" "opaque count modules require an explicit checked finalizer"
      unless finish.fn.body matches .provider .. do
        entry.fail s "S_RESOURCE" "opaque count modules require an explicit checked finalizer"
  if (g.site? (·.facts.scopedOwner)).isSome then entry.fail s "S_SCOPE" "opaque count modules exclude failure scopes"
  for group in g.units do
    if group.sums.any (mentionsOwner g group) then entry.fail s "S_RESOURCE" "opaque count modules exclude stored owning sums and transitions"
    for f in group.functions do
      let roles := f.fn.params.flatMap (fun p => p.type.toArray) ++ f.fn.result.toArray
      if !f.defined then
        for role in roles do
          for n in (match role with | .named t => #[t.text] | .result a b => #[a.text,b.text] | .host _ => #[]) do
            if let some (owner,localName) := ownerOf g group n then
              if owner != group.source.name.text then group.fail f.decl.name.toSite "S_VISIBILITY" s!"only {owner} may bind Core operations for {owner}.{localName}"
      if f.fn.result.any (mentionsOwner g group) && !acquisition g group f then
        entry.fail s "S_RESOURCE" "opaque count results require a defining ordinary acquisition prototype"
      if f.facts.count.isSome then
        let owners := f.fn.params.filter (fun p => p.type.any (fun t => t matches .named _ && mentionsOwner g group t))
        unless owners.size == 1 && (owners[0]!.mode == .edit || owners[0]!.mode == .view) && f.defined do
          entry.fail s "S_RESOURCE" "count loops require an ordinary retained edit or view helper"

def counts (g : Graph) : Except String Unit := do
  let some site := g.site? (·.facts.count) | return
  let (entry,s) := site
  let resources := g.units.filter (!·.resources.isEmpty)
  let marker := g.site? (·.facts.scopedOwner)
  if resources.isEmpty && marker.isSome then entry.fail s "S_SCOPE" "count failure scopes require a declared ordinary resource family"
  if resources.any (·.resources.any (·.2.isNone)) || g.units.any (·.operations) then
    entry.fail s "S_OPERATION" "count iteration excludes pending duties and private operation units"
  if g.units.size > 1 && g.units.any (·.hasView "Bytes") then byteGraph g site
  if g.units.any (·.hasView "Words") then wordCounts g site
  for group in g.units do
    if group.hasView "Bytes" then
      if g.units.size == 1 && (!resources.isEmpty || !group.source.imports.isEmpty || group.projections || group.hasHost) then
        entry.fail s "S_VIEW" "count/Bytes composition requires one standalone parsed owner-free module without host or projection groups"
      if group.viewOutsideParameters "Bytes" then
        entry.fail s "S_VIEW" "count/Bytes composition permits builtin Bytes only as an incoming parameter"
    if !resources.isEmpty && (group.projections || group.hasHost) then
      entry.fail s "S_VIEW" "owner/count composition excludes host and projection-group mixtures"
  if resources.isEmpty then return
  let group := resources[0]!
  if g.units.size > 1 || !group.source.imports.isEmpty || group.resources.any (·.1.isPublic) then return ← opaqueOwners g site
  if group.resources.size > 1 && !group.sums.any (mentionsOwner g group) then
    entry.fail s "S_RESOURCE" "private phase count graphs require a resource-bearing outcome"
  unless localTransitionSums g group do
    entry.fail s "S_RESOURCE" "owner/count stored sums require private ordinary owner-first scalar arms"
  for f in group.functions do
    let ownerRole := f.fn.result.any (mentionsOwner g group) || f.fn.params.any (fun p => p.type.any (mentionsOwner g group))
    if ownerRole && f.decl.isPublic then entry.fail s "S_RESOURCE" "owner/count boundaries exclude public owners"
    if f.fn.result.any (mentionsOwner g group) && !acquisition g group f then
      entry.fail s "S_RESOURCE" "owner/count results require a private ordinary acquisition prototype"
    if ownerRole && (f.fn.body matches .provider ..) then
      if let some (where_,at_) := marker then where_.fail at_ "S_SCOPE" "count failure scopes exclude explicit resource instances"

/-- Ordinary Source admits four live owners. Count loops with module or explicit
    provider bindings have been qualified with one retained owner. -/
def ownerLimit (g : Graph) : Nat := Id.run do
  if (g.site? (·.facts.count)).isNone then return 4
  if g.units.size != 1 then return 1
  let u := g.units[0]!
  if u.resources.size != 1 || !u.source.imports.isEmpty || u.resources[0]!.1.isPublic then return 1
  if u.functions.any (fun f => (f.fn.body matches .provider ..) &&
      (f.fn.result.any (mentionsOwner g u) || f.fn.params.any (fun p => p.type.any (mentionsOwner g u)))) then return 1
  return 4

end Vive.Surface.Profiles
