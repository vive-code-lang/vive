-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Profiles.Facts

namespace Vive.Surface.Profiles

private def publicRoot (u : ModuleFacts) (kind : String) (f : FunctionFacts) :=
  f.decl.isPublic && (u.roots kind f).any (fun p => p.mode == .view || (kind == "Bytes" && p.mode == .edit))

private def forwardingView (g : Graph) (u : ModuleFacts) (kind : String) (f : FunctionFacts) := Id.run do
  let .forwarding name bindings := f.fn.body | return false
  let some (v,target) := g.target? u name.text | return false
  return name.text.contains '.' && target.decl.isPublic && target.defined && (v.roots kind target).any fun param =>
    (param.mode == .view || (kind == "Bytes" && param.mode == .edit)) && !bindings.any (·.1.text == param.name.text)

/-- In an ordinary Source DAG, the entry must expose an incoming root. When a
    module involves an external provider, only the supported direct library
    boundary grants access; a private or literal-bound root does not. -/
private def graphViews (g : Graph) (kind : String) (allowRecords ordinary : Bool)
    (site : ModuleFacts × Site) (message : String) : Except String Unit := do
  let (where_,s) := site
  let bad := where_.fail s "S_VIEW" message
  for u in g.units do
    if !u.resources.isEmpty || u.projections || u.hasHost ||
        u.hasView (if kind == "Bytes" then "Words" else "Bytes") then bad
    if kind == "Bytes" && u.viewOutsideParameters "Bytes" then bad
  if ordinary && g.sourceBodies allowRecords then
    let some top := g.root? | bad
    unless top.functions.any (publicRoot top kind) do bad
  else
    unless g.pair do bad
    for u in g.units do
      if kind == "Words" && u.functions.any (fun f => match f.fn.body with
          | .forwarding .. => !(forwardingView g u kind f)
          | .operation .. => true
          | _ =>
            let roots := u.roots kind f
            f.decl.isPublic && !roots.isEmpty &&
              (!f.defined || roots.size != 1 || roots.any (·.mode != .view))) then bad
      unless u.functions.any (fun f => f.decl.isPublic &&
        ((f.defined && publicRoot u kind f) || forwardingView g u kind f)) do bad

private def checkWordForwarding (g : Graph) : Except String Unit := do
  let mut aliases := #[]
  let mut dependents : Std.HashMap (String × String) (Array (String × String)) := {}
  let mut marked : Std.HashSet (String × String) := {}
  let mut pending := #[]
  for u in g.units do
    for f in u.functions do
      let key := (u.source.name.text,f.decl.name.text)
      unless (u.roots "Words" f).isEmpty do
        marked := marked.insert key
        pending := pending.push key
      let .forwarding n bindings := f.fn.body | continue
      let candidate := g.target? u n.text
      aliases := aliases.push (u,key,n,bindings,candidate)
      if let some (v,target) := candidate then
        let dest := (v.source.name.text,target.decl.name.text)
        dependents := dependents.alter dest (fun xs => some ((xs.getD #[]).push key))
  if aliases.isEmpty then return
  while !pending.isEmpty do
    let dest := pending.back!
    pending := pending.pop
    for key in dependents.getD dest #[] do
      unless marked.contains key do
        marked := marked.insert key
        pending := pending.push key
  let pureGraph := g.pair && !g.units.any (fun x => !x.resources.isEmpty || x.projections || x.hasView "Bytes" || x.hasHost)
  let counted := (g.site? (·.facts.count)).isSome
  for (u,key,n,bindings,candidate) in aliases do
    unless marked.contains key || (n.text.contains '.' && candidate.isNone) do continue
    unless pureGraph do u.fail n.toSite "S_VIEW" "Words forwarding requires complete two-module current authority"
    if counted then u.fail n.toSite "S_VIEW" "Words forwarding excludes count loops"
    let bad := u.fail n.toSite "S_FORWARD" "Words forwarding requires one direct imported Source target"
    let some (v,target) := candidate | bad
    unless n.text.contains '.' do bad
    unless target.decl.isPublic do u.fail n.toSite "S_VISIBILITY" "Words forwarding target is not public in its declaring module"
    unless target.defined do u.fail n.toSite "S_FORWARD" "Words forwarding target requires an ordinary defined Source body"
    let roots := v.roots "Words" target
    if roots.size != 1 || roots[0]!.mode != .view then u.fail n.toSite "S_VIEW" "Words forwarding requires one exact readonly incoming root"
    for (formal,_) in bindings do
      if formal.text == roots[0]!.name.text then u.fail formal.toSite "S_FORWARD" "Words roots cannot be bound to forwarding literals"
      unless target.fn.params.any (·.name.text == formal.text) do u.fail formal.toSite "S_FORWARD" "forwarding bindings must name distinct target formals"

def byteGraph (g : Graph) (site : ModuleFacts × Site) : Except String Unit :=
  graphViews g "Bytes" true true site (if g.sourceBodies true then "Source byte modules require complete rooted acyclic authority" else
    "count/Bytes modules require complete two-module client/library authority")

def wordCounts (g : Graph) (site : ModuleFacts × Site) : Except String Unit := do
  let (u,s) := site
  let message := "count/Words composition requires complete owner-free readonly Source authority"
  unless g.sourceBodies do u.fail s "S_VIEW" message
  if g.units.size > 1 then graphViews g "Words" false true site message
  for group in g.units do
    if !group.resources.isEmpty || group.projections || group.hasHost || group.hasView "Bytes" || group.viewOutsideParameters "Words" then
      u.fail s "S_VIEW" message
    for f in group.functions do
      let roots := group.roots "Words" f
      if roots.size > 1 || roots.any (·.mode != .view) then u.fail s "S_VIEW" message

private def checkMutable (g : Graph) (site : ModuleFacts × Site) : Except String Unit := do
  let (u,s) := site
  if g.units.size > 1 then
    byteGraph g site
    if g.units.any (fun x => !x.source.imports.isEmpty && x.functions.any (·.external)) then
      u.fail s "S_VIEW" "mutable byte clients require Source wrappers or forwarding declarations"
  else if u.projections || !u.source.imports.isEmpty then u.fail s "S_VIEW" "mutable bytes require complete standalone module authority"
  if g.units.any (!·.resources.isEmpty) then u.fail s "S_VIEW" "mutable bytes exclude resources"
  if g.units.any (·.records) && !g.sourceBodies true then u.fail s "S_VIEW" "mutable byte records require Source helper bodies"
  for group in g.units do
    if group.hasHost || group.hasView "Words" then u.fail s "S_VIEW" "mutable bytes exclude host and Words inputs"
    if group.operations then u.fail s "S_VIEW" "mutable bytes exclude operation units"
    if group.sums.any (group.carrier "Bytes") then u.fail s "S_VIEW" "mutable bytes exclude view-bearing outcomes"
    for f in group.functions do
      if let .forwarding .. := f.fn.body then
        if g.units.size != 2 || group.source.imports.isEmpty then u.fail s "S_VIEW" "mutable byte forwarding requires the checked client import"
      if f.fn.result.any (group.carrier "Bytes") then u.fail s "S_VIEW" "incoming views cannot be returned"
      let roots := group.roots "Bytes" f
      if roots.size > 1 || roots.any (fun p => p.mode != .view && p.mode != .edit) then
        u.fail s "S_VIEW" "byte functions require one explicit edit or view root"
      if f.facts.capture.isSome then u.fail s "S_VIEW" "mutable byte roots cannot be captured"
      if f.facts.localTypes.any (fun t => t.text == "Bytes" && !group.declared.contains "Bytes") then
        u.fail s "S_VIEW" "incoming views cannot be stored as locals"

/-- Check features whose authority comes from the full source graph. Values
    named Bytes or Words by a local declaration remain ordinary nominal values. -/
def viewGraph (g : Graph) : Except String Unit := do
  let words := g.units.any (fun u => u.functions.any (fun f => !(u.roots "Words" f).isEmpty))
  if words then
    checkWordForwarding g
    if let some site := g.site? (·.facts.window) then
      if g.units.size > 1 then graphViews g "Words" false true site "Words windows require complete two-module Source authority"
      else if site.1.projections || !site.1.source.imports.isEmpty then
        site.1.fail site.2 "S_VIEW" "Words windows require complete standalone module authority"
  for u in g.units do
    if let some s := u.functions.findSome? (fun f => (u.roots "Bytes" f).findSome?
        fun p => if p.mode == .edit then some p.name.toSite else none) then
      checkMutable g (u,s)
      break

/-- Validate signatures after feature composition, so a graph that carries
    multiple authorities is diagnosed at the operation that combines them. -/
def viewRoots (g : Graph) : Except String Unit := do
  let incoming := fun kind => g.units.any (fun u => u.functions.any (fun f => !(u.roots kind f).isEmpty))
  let words := incoming "Words"
  let bytes := incoming "Bytes"
  let resources := g.units.any (!·.resources.isEmpty)
  if words || bytes || resources then
    for u in g.units do
      if u.projections then
        for d in u.source.declarations do
          if let .projection members _ := d.value then
            if let some member := members[0]? then
              u.fail member.toSite "S_VIEW" "the first host profile excludes builtin Bytes, Words and resource mixtures across the Source graph"
  if let some (u,s) := g.site? (·.facts.fieldUpdate) then
    if words || bytes || g.units.any (fun group => group.hasHost || group.operations) then
      u.fail s "S_UNSUPPORTED" "field replacement excludes host, view and operation protocols"
  for u in g.units do
    if let some (.host at_) := u.sums.find? (· matches .host _) then
      let s := u.functions[0]?.map (·.decl.name.toSite) |>.getD at_.toSite
      u.fail s "S_UNSUPPORTED" "host roots cannot be carried in outcomes"
    for f in u.functions do
      let ws := u.roots "Words" f
      let bs := u.roots "Bytes" f
      let host := f.fn.params.filter (fun p => p.type.any (· matches .host _))
      if host.size > 2 then u.fail f.decl.name.toSite "S_VIEW" "the first host profile admits at most two incoming roots per function"
      if f.fn.result.any (· matches .host _) then u.fail f.decl.name.toSite "S_UNSUPPORTED" "host roots cannot be returned or carried in outcomes"
      if let some first := host[0]? then
        if words || bytes || resources then
          u.fail first.name.toSite "S_VIEW" "the first host profile excludes builtin Bytes, Words and resource mixtures across the Source graph"
        if host.any (·.mode != .view) then u.fail first.name.toSite "S_VIEW" "host roots require explicit view access"
        if f.fn.body matches .provider .. then u.fail f.decl.name.toSite "S_LIBRARY" "host prototypes require exact provider names, not explicit instances"
      if let some first := ws[0]? then
        if bytes then u.fail first.name.toSite "S_VIEW" "the first Words profile excludes builtin Bytes/Words mixtures across the Source graph"
        if resources then u.fail first.name.toSite "S_VIEW" "the first Words profile excludes resource mixtures"
        if ws.size > 1 then u.fail first.name.toSite "S_VIEW" "the first Words profile admits at most one incoming root per function"
        if ws.any (·.mode != .view) then u.fail first.name.toSite "S_VIEW" "word spans require an explicit Words/view signature"
      if let some first := bs[0]? then
        if resources then u.fail first.name.toSite "S_VIEW" "byte experiment excludes resources and shadowed Bytes"
        if bs.size > 1 then u.fail first.name.toSite "S_VIEW" "byte experiment admits one incoming root per function"
        if bs.any (fun p => p.mode != .view && p.mode != .edit) then u.fail first.name.toSite "S_VIEW" "byte roots require an explicit Bytes/view signature"

end Vive.Surface.Profiles
