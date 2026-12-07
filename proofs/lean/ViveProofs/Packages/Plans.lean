-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Products
import ViveProofs.Packages.BankWrites.Conflicts

/-! VC-012/013/017. Connect the package driver's actual link plan to
    the concrete instances, per-object dependency closures, public host
    adapters, installed provider grants and saved-bank requirements. -/
namespace ViveProofs.Packages.Plans
open Vive.Core Vive.Compiler.Package

variable {separate : Std.HashSet String}
open ViveProofs.Packages.Units (Row)
open ViveProofs.Packages.Layout (Names Links Summaries)
open ViveProofs.Packages.Products (Included)

structure Certificate (p : Checked) (exports : List Export) (trusted : List String) (o : RecipeOptions)
    (objects : Links) (archive : Names) (closed : Bool) (selection : Option Selection) (out : LinkPlan)
    (l : Placement) (workers hosts : List Row) : Prop where
  prepared : Placement.prepare p exports trusted o.summaries objects archive closed selection o.separate o.inlineCalls = .ok l
  units : Products.Assembled l exports o out workers hosts

variable {p : Checked} {exports : List Export} {trusted : List String} {summaries : Summaries}
  {optimize : Bool} {objects : Links} {archive : Names} {debugDirs? : Option (List (String × String))}
  {closed : Bool} {selection : Option Selection} {out : LinkPlan} {l : Placement} {o : RecipeOptions}
  {ws hs : List Row} {n : String} {r : Recipe}

theorem Certificate.layout (h : Certificate p exports trusted o objects archive closed selection out l ws hs) :
    Layout.Derived l p exports trusted o.summaries objects archive closed selection := Layout.derived h.prepared

theorem planned (ran : plan p exports trusted summaries optimize objects archive debugDirs? closed selection separate = .ok out) :
    ∃ l ws hs, Certificate p exports trusted ⟨summaries,optimize,debugDirs?,separate⟩ objects archive closed selection out l ws hs := by
  obtain ⟨layout,prepared,issued⟩ := Result.bind_ok ran
  obtain ⟨ws,hs,units⟩ := Products.linked issued
  exact ⟨layout,ws,hs,prepared,units⟩

/-- The pure operation invoked by packageCore after reading the
    request and its typed archive images. -/
theorem compiled {request : LinkRequest} {units : List Vive.Compiler.Package.Unit}
    (ran : request.compile units = .ok out) :
    ∃ program placement workers hosts, link units = .ok program ∧
      Certificate program request.exports request.trusted (request.options units)
        (.ofList request.objectCalls) (.ofList request.archiveWorkers) request.closed request.selection
        out placement workers hosts := by
  obtain ⟨program,linked,plan⟩ := Result.bind_ok ran
  obtain ⟨placement,workers,hosts,cert⟩ := planned plan
  exact ⟨program,placement,workers,hosts,linked,cert⟩

theorem accepts : (∃ out, plan p exports trusted summaries optimize objects archive debugDirs? closed selection separate = .ok out) ↔
    let options : RecipeOptions := ⟨summaries,optimize,debugDirs?,separate⟩
    ∃ l ws hs, Placement.prepare p exports trusted summaries objects archive closed selection separate options.inlineCalls = .ok l ∧
      Products.Produced l exports options ws hs := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨l,ready,linked⟩ := Result.bind_ok hit
    obtain ⟨ws,hs,h⟩ := Products.linked linked
    exact ⟨l,ws,hs,ready,h.toProduced⟩
  · rintro ⟨l,ws,hs,ok,made⟩
    obtain ⟨out,ran⟩ := Products.accepted.mpr ⟨ws,hs,made⟩
    exact ⟨out,by unfold plan; dsimp only; rw [ok]; exact ran⟩

/-- The source read list is exact even for polymorphic and recursive
    dependencies. The set of roots is supplied by the host or its slice. -/
theorem reads (ran : plan p exports trusted summaries optimize objects archive debugDirs? closed selection separate = .ok out) :
    n ∈ out.reads ↔ ∃ i, Instances.Needed p ((rootsFor selection exports).map Instances.concrete) i ∧ i.name = n := by
  obtain ⟨_,_,_,h⟩ := planned ran
  rw [h.units.sources,h.layout.reads]

def Worker (out : LinkPlan) (n : String) := ∃ r ∈ out.units, r.host = false ∧ r.symbol = n

def Host (out : LinkPlan) (n : String) := ∃ r ∈ out.units, r.host ∧ r.symbol = n

def Selected (exports : List Export) (s : Option Selection) (e : Export) :=
  e ∈ exports ∧ e.host ∧ Layout.Requested s e.symbol

/-- A saved stack is needed when an occupied bank can enter the worker
    and some transitive operation uses it. Protocol operations require
    their runtime independently of bank freshness. -/
def Runtime (g : Checked) (hostOnly : Bool) (banks : List String) (n : String) :=
  ((hostOnly = false ∨ n ∈ banks) ∧ Environment.Requires g n 0) ∨ Environment.Requires g n 3

namespace Certificate
variable (h : Certificate p exports trusted o objects archive closed selection out l ws hs)
include h

theorem worker_request : Worker out n ↔ n ∈ l.entries := by
  constructor
  · rintro ⟨r,mem,worker,rfl⟩
    exact (h.units.internal mem worker).1
  · intro mem
    obtain ⟨r,u,order,hit,cert⟩ := h.units.worker mem
    exact ⟨r,hit.1,cert.internal,cert.symbol⟩

theorem workers : Worker out n ↔ Layout.Candidate l.workers l.convention exports objects closed selection n ∧ Layout.Requested selection n :=
  h.worker_request.trans h.layout.selected

theorem host_request : e ∈ l.hosts exports ↔ Selected exports selection e := by
  simp only [Placement.hosts,List.mem_filter,Bool.and_eq_true,h.layout.mask,Layout.wanted_iff,Selected]

theorem hosts : Host out n ↔ ∃ entry, Selected exports selection entry ∧ entry.symbol = n := by
  constructor
  · rintro ⟨r,m,host,rfl⟩
    obtain ⟨e,used,_,_,cert⟩ := h.units.publicEntry m host
    exact ⟨e,h.host_request.mp used,cert.symbol.symm⟩
  · rintro ⟨e,used,rfl⟩
    obtain ⟨r,_,m,cert⟩ := h.units.host (h.host_request.mpr used)
    exact ⟨r,m.1,cert.host,cert.symbol⟩

theorem fact : (n,b) ∈ out.facts ↔ Worker out n ∧ l.facts.read n = b := by rw [h.units.fact,h.worker_request]

theorem features (member : (n,b) ∈ out.facts) : b.flags.testBit bit ↔ Environment.Requires l.workers.graph n bit := by
  rw [←(h.fact.mp member).2,h.layout.flags_exact]

/-- Each translation unit inherits the features of its complete root,
    including callees represented only by an object boundary. -/
theorem recipe_features (mem : r ∈ out.units) :
    r.flags.testBit bit ↔ Environment.Requires l.workers.graph r.root bit := by
  cases host : r.host
  · obtain ⟨_,_,_,_,cert⟩ := h.units.internal mem host
    rw [cert.entry,cert.flags,h.layout.convention.flags,Layout.flags,Environment.environment_iff]
  · obtain ⟨_,_,_,_,cert⟩ := h.units.publicEntry mem host
    rw [cert.entry,cert.flags,h.layout.convention.flags,Layout.flags,Environment.environment_iff]

theorem grants (member : (n,b) ∈ out.facts) (defined : suppliedLeaf l.workers.graph.records l.workers.byName[n]!.decl = none) :
    ∃ abi, b.body = Body.pack (opaqueBody l.workers.byName[n]! abi) ∧ abi.symbol = n ∧
      (∀ k, k ∈ abi.grants ↔ Grants.Requires l.workers.graph n k) ∧ abi.grants ⊆ trusted ∧
      (abi.fp ↔ Environment.Requires l.workers.graph n 1) ∧
      (abi.clobbersFP ↔ Environment.Requires l.workers.graph n 4) ∧
      (abi.parallel ↔ Environment.Requires l.workers.graph n 2) ∧ abi.banks = l.convention.banked n := by
  rw [←(h.fact.mp member).2]
  exact h.layout.linked defined

/-- An emitted boundary grants exclusive access exactly at the
    banked byte-view positions that can forward to a conflict. -/
theorem bank_writes (member : (n,b) ∈ out.facts) (defined : suppliedLeaf l.workers.graph.records l.workers.byName[n]!.decl = none) :
    ∃ abi, b.body = Body.pack (opaqueBody l.workers.byName[n]! abi) ∧
      ∀ i, i ∈ abi.byteBankWrites ↔ BankWrites.Required l.workers.graph l.workers.byName l.convention.banked n i := by
  obtain ⟨_,_,get⟩ := h.layout.facts
  obtain ⟨abi,auth,shape⟩ := (get n).defined defined
  obtain ⟨_,ran,positions⟩ := auth.writes
  exact ⟨abi,(h.fact.mp member).2 ▸ shape,fun i => positions.symm ▸ BankWrites.required_iff ran⟩

theorem banks : n ∈ out.bankRoots ↔ BankRoots.Required out.nodes
    (BankRoots.sources l.workers objects) (hostOnly closed exports archive) selection n := by
  rw [h.units.banks,h.units.nodes,h.layout.required]

theorem runtime : l.convention.runtime n ↔ Runtime l.workers.graph (hostOnly closed exports archive) out.bankRoots n := by
  rw [Runtime,h.units.banks,h.layout.runtime]

theorem native (mem : r ∈ out.units) (internal : r.host = false) :
    Layout.Candidate l.workers l.convention exports objects closed selection r.symbol ∧ Layout.Requested selection r.symbol ∧
      (r.runtime ↔ Runtime l.workers.graph (hostOnly closed exports archive) out.bankRoots r.symbol) ∧
      (r.freshBanks ↔ hostOnly closed exports archive ∧ r.symbol ∉ out.bankRoots) ∧
      ∃ u order, Included out r u ∧ WorkerRecipe.Certificate l o r.symbol r u order := by
  obtain ⟨chosen,u,order,pair,cert⟩ := h.units.internal mem internal
  obtain ⟨parent,request⟩ := h.layout.selected.mp chosen
  exact ⟨parent,request,by rw [cert.runtime,h.runtime],by rw [cert.fresh,h.units.banks,h.layout.fresh],u,order,pair,cert⟩

theorem external (mem : r ∈ out.units) (host : r.host) :
    ∃ e, Selected exports selection e ∧
      (r.runtime ↔ Runtime l.workers.graph (hostOnly closed exports archive) out.bankRoots (HostRecipe.root l e) ∨
        HostRecipe.owner l e) ∧ ∃ u, Included out r u ∧ HostRecipe.Certificate l o e r u := by
  obtain ⟨e,chosen,u,pair,cert⟩ := h.units.publicEntry mem host
  exact ⟨e,h.host_request.mp chosen,by rw [cert.runtime,h.runtime],u,pair,cert⟩

theorem omitted (skip : ¬Layout.Requested selection n) : ∀ r ∈ out.units, r.symbol ≠ n := by
  intro r mem same
  cases host : r.host
  · exact skip (h.workers.mp ⟨r,mem,host,same⟩).2
  · obtain ⟨e,used,name⟩ := h.hosts.mp ⟨r,mem,host,same⟩
    exact skip (name ▸ used.2.2)


theorem host_binding (picked : Selected exports selection e) :
    e.name ∈ out.reads ∧ ∃ src body, p.findProc? e.name = some src ∧
      l.workers.root e.name = workerSymbol p.records src (Instances.concrete e.name) ∧
      l.workers.byName[l.workers.root e.name]? = some body := by
  obtain ⟨_,_,b⟩ := h.layout.sources
  have present := h.layout.host picked.1 picked.2.1 picked.2.2
  obtain ⟨need,rest⟩ := b.binding_origin present
  rw [h.units.sources,b.reads_iff]
  exact ⟨⟨_,need,rfl⟩,rest⟩

theorem selected_entry (picked : Selected exports selection e) :
    ∃ source r u, p.findProc? e.name = some source ∧ Included out r u ∧ HostRecipe.Certificate l o e r u ∧
      r.root = workerSymbol p.records source (Instances.concrete e.name) := by
  obtain ⟨_,src,_,find,symbol,_⟩ := h.host_binding picked
  obtain ⟨r,u,pair,cert⟩ := h.units.host (h.host_request.mpr picked)
  exact ⟨src,r,u,find,pair,cert,by rw [cert.entry,HostRecipe.root,Workers.exportRoot,symbol]⟩

theorem public_entry (selected : Selected exports selection e) (_bound : e.name ∈ rootsFor selection exports) :
    ∃ source r u, p.findProc? e.name = some source ∧ Included out r u ∧ HostRecipe.Certificate l o e r u ∧
      r.root = workerSymbol p.records source (Instances.concrete e.name) :=
  h.selected_entry selected

theorem stateless (entry : Selected exports selection e) (inline : e.headerInline) :
    ∀ n, HostRecipe.Needed l e n → HostRecipe.Stateless l e n := by
  obtain ⟨_,_,_,cert⟩ := h.units.host (h.host_request.mpr entry)
  intro n needed
  exact (HostRecipe.eligible_iff h.layout).mp ((cert.header.inlined inline).1 n needed)

end Certificate

theorem published (ran : plan p exports trusted summaries optimize objects archive debugDirs? closed selection separate = .ok out) :
    Host out n ↔ ∃ e, Selected exports selection e ∧ e.symbol = n :=
  let ⟨_,_,_,h⟩ := planned ran; h.hosts

/-- Every selected host is bound to a concrete source in the reads,
    including hosts reached through another selected anchor. -/
theorem compiled_host {req : LinkRequest} (ran : req.compile us = .ok out) :
    ∃ p, link us = .ok p ∧ ∀ e, Selected req.exports req.selection e →
      ∃ src r, e.name ∈ out.reads ∧ p.findProc? e.name = some src ∧ r ∈ out.units ∧ r.host ∧
        r.symbol = e.symbol ∧ r.entryRanges = e.entryRanges ∧
          r.root = workerSymbol p.records src (Instances.concrete e.name) := by
  obtain ⟨p,_,_,_,loaded,cert⟩ := compiled ran
  refine ⟨p,loaded,fun e picked => ?_⟩
  obtain ⟨src,r,_,find,mem,form,roots⟩ := cert.selected_entry picked
  exact ⟨src,r,(cert.host_binding picked).1,find,mem.1,form.host,form.symbol,form.ranges,roots⟩

/-- A full request always binds its host root. Its public recipe retains
    the caller's external symbol and the exact declared scalar bounds. -/
theorem host_origin (ran : plan p exports trusted summaries optimize objects archive debugDirs? closed none separate = .ok out)
    (entry : e ∈ exports) (host : e.host) :
    ∃ source r, p.findProc? e.name = some source ∧ r ∈ out.units ∧ r.host ∧ r.symbol = e.symbol ∧
      r.entryRanges = e.entryRanges ∧ r.root = workerSymbol p.records source (Instances.concrete e.name) := by
  obtain ⟨_,_,_,h⟩ := planned ran
  obtain ⟨src,r,_,read,mem,cert,roots⟩ := h.public_entry ⟨entry,host,True.intro⟩ (List.mem_map.mpr ⟨e,entry,rfl⟩)
  exact ⟨src,r,read,mem.1,cert.host,cert.symbol,cert.ranges,roots⟩

/-- Local replacements required by a prebuilt object have their own
    recipe, including private definitions with one source caller. -/
theorem referenced (h : Certificate p exports trusted o objects archive closed none out l ws hs)
    (member : n ∈ l.workers.index.definitions) (provided : objects.isEmpty = false)
    (ref : Objects.Reference l.workers.byName (.ofList l.workers.index.definitions) objects n) : Worker out n :=
  h.worker_request.mpr (Layout.referenced h.layout member provided ref)

end ViveProofs.Packages.Plans
