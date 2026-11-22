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

/-- A complete entry-rooted acyclic Words graph may contain exactly one
    import-free provider-owning library. Every external function in it is a
    private, explicitly typed, nongeneric, effect-unannotated prototype with
    exactly one builtin Words root in view mode and every other parameter in
    value mode; every other function in the graph is an ordinary Source
    statement body. The library and the entry each expose a public defined
    function with an incoming builtin Words root. Records, resources
    including resident declarations, Bytes carriers, host carriers,
    projections, operation units, static forwarding and Words outside bare
    incoming parameters stay excluded graph-wide, including unused
    declarations. Every Words root is readonly: there is no Words edit
    alternative. -/
private def wordProviderLeafDAG (g : Graph) : Bool := Id.run do
  let excluded := g.units.any fun u =>
    !u.resources.isEmpty || u.records || u.projections || u.hasHost ||
    u.operations || u.viewOutsideParameters "Words" || u.hasView "Bytes" ||
    u.functions.any fun f => match f.fn.body with
      | .forwarding .. => true
      | .operation .. => true
      | _ => false
  if excluded then return false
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
  unless leaf.functions.any fun f => f.defined && publicRoot leaf "Words" f do
    return false
  let some top := g.root? | return false
  unless top.functions.any fun f => f.defined && publicRoot top "Words" f do
    return false
  return true

/-- A complete entry-rooted acyclic byte graph may contain exactly one
    import-free provider-owning library. Every function outside that library
    must have an ordinary Source statement body. Within the library, every
    function must have either an ordinary Source statement body or a private,
    explicitly typed, nongeneric readonly-byte provider prototype. The library
    must expose an ordinarily defined public function with an incoming builtin
    Bytes view/edit root, and so must the entry. Domain/value-only
    dependencies require no artificial byte API. Records, resources, host
    carriers, Words carriers, projections, operation units and static
    forwarding stay outside this profile, including unused declarations. -/
private def byteProviderLeafDAG (g : Graph) : Bool := Id.run do
  let excluded := g.units.any fun u =>
    !u.resources.isEmpty || u.records || u.projections || u.hasHost ||
    u.operations || u.hasView "Words" ||
    u.functions.any fun f => match f.fn.body with
      | .forwarding .. => true
      | .operation .. => true
      | _ => false
  if excluded then return false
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
  unless leaf.functions.any fun f => f.defined && publicRoot leaf "Bytes" f do
    return false
  let some top := g.root? | return false
  unless top.functions.any fun f => f.defined && publicRoot top "Bytes" f do
    return false
  return true

/-- In an ordinary Source DAG, the entry must expose an incoming root. When a
    module involves an external provider, only the supported direct library
    boundary grants access; a private or literal-bound root does not. -/
private def graphViews (g : Graph) (kind : String) (allowRecords ordinary : Bool)
    (site : ModuleFacts × Site) (message : String) : Except String Unit := do
  let (where_,s) := site
  let bad := where_.fail s "S_VIEW" message
  for u in g.units do
    if !u.resources.isEmpty || u.projections || u.hasHost then bad
    if kind == "Bytes" && u.viewOutsideParameters "Bytes" then bad
  let wordProviderGraph := kind == "Words" &&
    g.units.any (fun u => u.functions.any fun f => f.external)
  if ordinary &&
      (g.sourceBodies allowRecords ||
        (kind == "Bytes" && byteProviderLeafDAG g) ||
        (kind == "Words" && wordProviderLeafDAG g)) then
    let some top := g.root? | bad
    unless top.functions.any (publicRoot top kind) do bad
  else if wordProviderGraph then
    -- A Words graph carrying provider prototypes MUST satisfy the leaf
    -- profile; the legacy two-module pair gate must not admit it instead.
    bad
  else
    unless g.pair do bad
    for u in g.units do
      if kind == "Words" && u.functions.any (fun f => match f.fn.body with
          | .forwarding .. => !(forwardingView g u kind f)
          | .operation .. => true
          | _ =>
            let roots := u.roots kind f
            f.decl.isPublic && !roots.isEmpty &&
              (!f.defined || roots.any (·.mode != .view))) then bad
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
  let pureGraph := g.pair && !g.units.any (fun x => !x.resources.isEmpty || x.projections || x.hasHost)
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
    if roots.isEmpty || roots.any (·.mode != .view) then u.fail n.toSite "S_VIEW" "Words forwarding requires readonly incoming roots"
    for (formal,_) in bindings do
      if roots.any (·.name.text == formal.text) then u.fail formal.toSite "S_FORWARD" "Words roots cannot be bound to forwarding literals"
      unless target.fn.params.any (·.name.text == formal.text) do u.fail formal.toSite "S_FORWARD" "forwarding bindings must name distinct target formals"

def byteGraph (g : Graph) (site : ModuleFacts × Site) : Except String Unit :=
  graphViews g "Bytes" true true site (if g.sourceBodies true then "Source byte modules require complete rooted acyclic authority" else
    if byteProviderLeafDAG g then "provider-backed byte modules require rooted Source authority and one private readonly provider leaf" else
    "count/Bytes modules require complete two-module client/library authority")

def wordCounts (g : Graph) (site : ModuleFacts × Site) : Except String Unit := do
  let (u,s) := site
  let message := "count/Words composition requires complete owner-free readonly Source authority"
  unless g.sourceBodies || wordProviderLeafDAG g do u.fail s "S_VIEW" message
  if g.units.size > 1 then graphViews g "Words" false true site message
  for group in g.units do
    if !group.resources.isEmpty || group.projections || group.hasHost || group.viewOutsideParameters "Words" then
      u.fail s "S_VIEW" message
    for f in group.functions do
      let roots := group.roots "Words" f
      if roots.any (·.mode != .view) then u.fail s "S_VIEW" message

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
    if group.hasHost then u.fail s "S_VIEW" "mutable bytes exclude host inputs"
    if group.operations then u.fail s "S_VIEW" "mutable bytes exclude operation units"
    if group.sums.any (group.carrier "Bytes") then u.fail s "S_VIEW" "mutable bytes exclude view-bearing outcomes"
    for f in group.functions do
      if let .forwarding .. := f.fn.body then
        if g.units.size != 2 || group.source.imports.isEmpty then u.fail s "S_VIEW" "mutable byte forwarding requires the checked client import"
      if f.fn.result.any (group.carrier "Bytes") then u.fail s "S_VIEW" "incoming views cannot be returned"
      let roots := group.roots "Bytes" f
      if roots.any (fun p => p.mode != .view && p.mode != .edit) then
        u.fail s "S_VIEW" "byte parameters require explicit edit or view access"
      if f.facts.capture.isSome then u.fail s "S_VIEW" "mutable byte roots cannot be captured"
      if f.facts.localTypes.any (fun t => t.text == "Bytes" && !group.declared.contains "Bytes") then
        u.fail s "S_VIEW" "incoming views cannot be stored as locals"

/-- Check features whose authority comes from the full source graph. Values
    named Bytes or Words by a local declaration remain ordinary nominal values. -/
def viewGraph (g : Graph) : Except String Unit := do
  let words := g.units.any (fun u => u.functions.any (fun f => !(u.roots "Words" f).isEmpty))
  let wordPrototypes := g.units.any (fun u => u.functions.any fun f => f.external)
  if words then
    checkWordForwarding g
    if wordPrototypes then
      let mut site : Option (ModuleFacts × Site) := none
      for u in g.units do
        for f in u.functions do
          if !(u.roots "Words" f).isEmpty && site.isNone then
            site := some (u, f.decl.name.toSite)
      if let some (wu,s) := site then
        graphViews g "Words" false true (wu,s) "Words provider modules require complete rooted Source authority and one private readonly provider leaf"
    if let some site := g.site? (·.facts.window) then
      if g.units.size > 1 then graphViews g "Words" false true site "Words windows require complete two-module Source authority"
      else if site.1.projections || !site.1.source.imports.isEmpty then
        site.1.fail site.2 "S_VIEW" "Words windows require complete standalone module authority"
  for u in g.units do
    -- Both readonly and editable byte graphs route through the byte graph
    -- authority; a readonly-only composition previously bypassed it. Readonly
    -- graphs take only the authority gate: the mutable-byte exclusions keep
    -- their historical downstream diagnostics.
    if let some s := u.functions.findSome? (fun f => (u.roots "Bytes" f).findSome?
        fun _p => some f.decl.name.toSite) then
      let editable := g.units.any fun v => v.functions.any fun f =>
        (v.roots "Bytes" f).any (·.mode == .edit)
      let providerPrototypes := g.units.any fun v => v.functions.any fun f => f.external
      if editable then checkMutable g (u,s)
      else if providerPrototypes then byteGraph g (u,s)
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
        if resources then u.fail first.name.toSite "S_VIEW" "the first Words profile excludes resource mixtures"
        if ws.any (·.mode != .view) then u.fail first.name.toSite "S_VIEW" "word spans require an explicit Words/view signature"
      if let some first := bs[0]? then
        if resources then u.fail first.name.toSite "S_VIEW" "byte experiment excludes resources and shadowed Bytes"
        if bs.any (fun p => p.mode != .view && p.mode != .edit) then u.fail first.name.toSite "S_VIEW" "byte roots require an explicit Bytes/view signature"

end Vive.Surface.Profiles
