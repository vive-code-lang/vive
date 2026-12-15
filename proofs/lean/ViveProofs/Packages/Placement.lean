-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Link
import Vive.Core.CallEffects.Permissions.Proof
import ViveProofs.Packages.BankRoots
import ViveProofs.Packages.Workers
import ViveProofs.Packages.Grants.Order

/-! VC-012/017. Placement and calling convention of a native package,
    including the exported hosts, source workers and prebuilt objects. -/
namespace ViveProofs.Packages.Layout
open Vive.Core Vive.Compiler.Package

abbrev Names := Std.HashSet String
abbrev Links := Std.HashMap String (List String)
abbrev Summaries := Std.HashMap String CallSummary

variable {l : Placement} {p : Checked} {exports : List Export} {trusted : List String}
  {summaries : Summaries} {objects : Links} {archive : Names} {closed : Bool} {selection : Option Selection}

theorem cached (g : Checked) (read : String → α) (n : String) :
    (WorkerFacts.build g read).read n = read n := by
  let value := fun k => Thunk.mk fun _ => read k
  let add := fun (t : Std.HashMap String (Thunk α)) (q : CheckedProc) => t.insert q.decl.name (value q.decl.name)
  have eq (xs : List CheckedProc) : (xs.foldl add {}).getD n (value n) = value n := by
    induction xs using fromLast with
    | nil => simp
    | append_singleton xs q ih =>
      by_cases e : q.decl.name = n <;> simp [add,Std.HashMap.getD_insert,ih,e]
  change ((g.procs.foldl add {}).getD n (value n)).get = read n
  rw [eq]; rfl

def editors (w : Workers) := Std.HashMap.ofList w.graph.residentEdits

def deps (w : Workers) := dependencies (Std.HashMap.ofList w.graph.residentEdits)

def flags (w : Workers) := environment w.graph

def head (w : Workers) (es : List Export) (separate : Names) := w.headerEntries (deps w) es separate

theorem scalar (w : Workers) (es : List Export) (n : String) :
    (head w es separate).scalar n = w.scalarImport separate n := by
  unfold head Workers.headerEntries
  dsimp only
  split
  · rfl
  · exact cached w.graph (w.scalarImport separate) n

def describeNodes (w : Workers) (closed standalone : Bool) (head : HeaderEntries) (images : Std.HashMap String Native.RowImage := {}) :=
  w.graph.procs.map fun q => (q.decl.name,describe w (editors w) (flags w) closed standalone q head (images[q.decl.name]?.any (·.complete)))

def effects (g : Checked) (summaries : Summaries) :=
  EffectPlan.build g (InputPlan.analyze g) {
    lookup := fun n k => (summaries[n]?).getD (CallSummary.unknown k)
    isCallback := (Vive.HostView.ABI.direct none).isCallback }

/-- Facts installed on an opaque call when the provider keeps the body in its object. -/
structure Linked (w : Workers) (c : Convention) (grants : Links) (name : String) (abi : LinkedWorker) : Prop where
  symbol : abi.symbol = name
  retained : abi.retained = (InputPlan.analyze w.graph).getD name []
  readOnly : abi.readOnly = scalarPermissions w.graph w.byName[name]! abi.retained
  ownerReads : abi.ownerReads = StorageInputs.permissions ({} : StorageInputs.Reader w.graph) w.byName[name]!
  withoutDestinations : abi.withoutDestinations =
    StorageInputs.requirements w.byName[name]! ({} : StorageInputs.Reader w.graph).loans
  conditionalReads : abi.conditionalReads? = ({} : StorageInputs.Reader w.graph).reviews.get[name]?
  mayFault : ∃ r, w.graph.callRestrictions [] .noFault = .ok r ∧ abi.mayFault = r.blocked.contains name
  banks : abi.banks = c.banked name
  writes : ∃ table, BankEffects.byteBankWrites w.graph w.byName c.banked = .ok table ∧
    abi.byteBankWrites = table.getD name []
  fp : abi.fp = ((flags w).getD name 0).testBit 1
  clobbersFP : abi.clobbersFP = ((flags w).getD name 0).testBit 4
  parallel : abi.parallel = ((flags w).getD name 0).testBit 2
  workers : ∃ r, w.graph.callRestrictions [] .concurrent = .ok r ∧ abi.workerSafe = !r.blocked.contains name
  isolated : ∃ r, w.graph.callRestrictions [] .isolated = .ok r ∧ abi.isolated = !r.blocked.contains name
  grants : abi.grants = orderedGrants (grants.getD name [])

structure Fact (w : Workers) (c : Convention) (summaries : Summaries) (grants : Links)
    (name : String) (fact : Boundary) : Prop where
  scalar : fact.scalarWorker = c.headers.scalar name
  summary : fact.effects = (effects w.graph summaries).published name name
  flags : fact.flags = (Layout.flags w).getD name 0
  outcome : fact.neverRefuses = w.byName[name]!.decl.withoutRefusal w.byName[name]!.code
  installed : (suppliedLeaf w.graph.records w.byName[name]!.decl).isSome → fact.body = Body.pack w.byName[name]!
  defined : suppliedLeaf w.graph.records w.byName[name]!.decl = none →
    ∃ abi, Linked w c grants name abi ∧ fact.body = Body.pack (opaqueBody w.byName[name]! abi)

private theorem made (abi : _root_.Unit → LinkedWorker) (policy : c.headers = head w exports separate)
    (h : Linked w c grants n (abi ())) :
    Fact w c summaries grants n (boundary w.graph.records w.byName[n]! abi ((flags w).getD n 0) ((effects w.graph summaries).published n n)
      ((head w exports separate).scalar n) image?) :=
  ⟨by rw [policy]; rfl,rfl,rfl,rfl,fun present => by simp [boundary,present],
    fun absent => ⟨abi (),h,by simp [boundary,absent]⟩⟩

def headers (w : Workers) (es : List Export) := w.headerWorkers (editors w) es

def initial (w : Workers) (c : Convention) (exports : List Export) (objects : Links) (closed : Bool) (selection : Option Selection) :=
  candidates w c (deps w) exports objects closed selection (headers w exports)

structure Derived (l : Placement) (p : Checked) (exports : List Export) (trusted : List String)
    (summaries : Summaries) (objects : Links) (archive : Names) (closed : Bool) (selection : Option Selection) : Prop where
  prepared : Workers.prepare p (rootsFor selection exports) trusted archive = .ok l.workers
  hosts : l.workers.checkHosts exports (Selection.mask selection) = .ok ()
  editors : l.editors = Layout.editors l.workers
  deps : l.dependencies = Layout.deps l.workers
  policy : l.closed = closed
  nodes : l.nodes = describeNodes l.workers closed (hostOnly closed exports archive) l.convention.headers l.images
  convention : BankRoots.Describes l.convention (flags l.workers) (hostOnly closed exports archive)
    l.nodes (BankRoots.sources l.workers objects) selection
  boundEntries : l.boundEntries = exports.foldl l.workers.addBoundEntry {}
  localRoots : l.localRoots = .ofList (exports.filterMap fun e =>
    if e.localBodies then l.workers.index.concrete[e.name]? else none)
  localCopies : l.localCopies.get = l.boundaries.filter (fun n =>
    (l.prices.getD n none).isSome && !l.convention.banked n)
  boundaries : l.boundaries = .ofList (initial l.workers l.convention exports objects closed selection)
  mask : l.mask = Selection.mask selection
  entries : l.entries = (initial l.workers l.convention exports objects closed selection).filter (wanted l.mask)
  prices : l.prices = .ofList (l.nodes.map fun (n,node) => (n,node.price))
  facts : ∃ table, originGrants l.workers.graph = .ok table ∧
    ∀ n, Fact l.workers l.convention summaries table n (l.facts.read n)

variable {config : LinkConfig}

private theorem configured (ran : Placement.prepare p exports trusted config = .ok l) :
    Derived l p exports trusted config.recipes.summaries config.objects config.archive config.closed config.selection ∧
      l.convention.headers = head l.workers exports config.recipes.separate := by
  obtain ⟨w,prepared,more⟩ := Result.bind_ok ran
  obtain ⟨_,hosts,more⟩ := Result.bind_ok more
  obtain ⟨policies,permitted,more⟩ := Result.bind_ok more
  obtain ⟨failures,workers,isolation⟩ := Checked.callPolicies_ok permitted
  obtain ⟨permits,grants,more⟩ := Result.bind_ok more
  obtain ⟨c,banks,more⟩ := Result.bind_ok more
  obtain ⟨writes,saved,done⟩ := Result.bind_ok more
  cases done
  have header := BankRoots.headers_eq banks
  refine ⟨?_,header⟩
  refine ⟨prepared,hosts,rfl,rfl,rfl,?_,BankRoots.prepared banks,rfl,rfl,rfl,rfl,rfl,rfl,rfl,permits,grants,fun n => ?_⟩
  · dsimp only [describeNodes]
    rw [header]
    rfl
  dsimp only
  rw [cached]
  apply made _ header
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨policies.faults,failures,rfl⟩,rfl,⟨writes,saved,rfl⟩,rfl,rfl,rfl,⟨policies.workers,workers,rfl⟩,
    ⟨policies.isolation,isolation,rfl⟩,rfl⟩

theorem derived (ran : Placement.prepare p exports trusted config = .ok l) :
    Derived l p exports trusted config.recipes.summaries config.objects config.archive config.closed config.selection := (configured ran).1

/-- A boundary recipe uses the same import policy as the header planner. -/
theorem scalar_choice (ran : Placement.prepare p exports trusted config = .ok l)
    (n : String) : (l.facts.read n).scalarWorker = l.workers.scalarImport config.recipes.separate n := by
  obtain ⟨facts,policy⟩ := configured ran
  obtain ⟨_,_,each⟩ := facts.facts
  rw [(each n).scalar,policy,scalar]

theorem images_disabled (disabled : config.recipes.inlineCalls = false)
    (ran : Placement.prepare p exports trusted config = .ok l) :
    l.images = {} := by
  unfold Placement.prepare at ran
  repeat' obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  cases Except.ok.inj ran
  simp [Workers.rowImages,disabled]

private theorem named (f : String → Bool) (names : List String) (m : n ∈ names) :
    (Std.HashMap.ofList (names.map fun k => (k,f k)))[n]? = some (f n) := by
  have lookup (xs : List String) (table : Std.HashMap String Bool) :
      (table.insertMany (xs.map fun k => (k,f k)))[n]? = if n ∈ xs then some (f n) else table[n]? := by
    induction xs generalizing table with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,Std.HashMap.insertMany_cons,ih]
      by_cases same : x = n
      · simp [same]
      · simp [same, Ne.symm same, Std.HashMap.getElem?_insert]
  cases names with
  | nil => simp at m
  | cons name tail =>
    simp only [List.map_cons,Std.HashMap.ofList_cons,lookup]
    rcases List.mem_cons.mp m with rfl | later <;> simp_all

/-- Full and sliced requests observe the same scalar and native exclusion
    tests on every resolved header entry, even with repeated exports. -/
theorem header_choice (ran : Placement.prepare p exports trusted config = .ok l)
    (entry : e ∈ exports) (asked : e.headerInline) (found : l.workers.index.concrete[e.name]? = some n) :
    let w := l.workers
    let q := w.byName[n]!
    l.convention.headers.direct[n]? = some (directEntry w.graph (deps w) q true fun k =>
      w.scalarImport config.recipes.separate k && !externalWorker config.recipes.separate q.decl.origin w.byName[k]!) := by
  let w := l.workers
  let names := exports.filterMap fun e => if e.headerInline then w.index.concrete[e.name]? else none
  have hit : n ∈ names := List.mem_filterMap.mpr ⟨e,entry,by simp [asked,w,found]⟩
  have live : ¬names.isEmpty := by simp only [List.isEmpty_iff]; exact List.ne_nil_of_mem hit
  rw [(configured ran).2]
  dsimp only [head, Workers.headerEntries]
  change ¬ (exports.filterMap fun e => if e.headerInline then l.workers.index.concrete[e.name]? else none).isEmpty at live
  simp only [if_neg live, cached]
  exact named _ names hit

def Requested : Option Selection → String → Prop
  | none, _ => True
  | some s, n => n ∈ s.selected

theorem wanted_iff : wanted (Selection.mask selection) n ↔ Requested selection n := by
  cases selection <;> simp [Selection.mask,wanted,Requested,Std.HashSet.contains_ofList]


theorem checkHosts_iff (w : Workers) (es : List Export) (mask : Option Names) :
    w.checkHosts es mask = .ok () ↔ w.missingHost es mask = none ∧ w.checkHosts es = .ok () := by
  have no : w.missingHost es none = none := rfl
  unfold Workers.checkHosts
  rw [no]
  cases w.missingHost es mask <;> simp [bind,Except.bind]

theorem coverage (w : Workers) (es : List Export) (mask : Names) :
    w.missingHost es (some mask) = none ↔
      ∀ e ∈ es, e.host → mask.contains e.symbol → e.name ∈ w.index.concrete := by
  simp [Workers.missingHost,Std.HashMap.mem_iff_contains]

theorem change_mask (original : Workers.prepare p (exports.map (·.name)) trusted archive = .ok w)
    (ok : w.checkHosts exports = .ok ()) (mask : Option Names) : w.checkHosts exports mask = .ok () := by
  rw [checkHosts_iff]
  refine ⟨?_,ok⟩
  cases mask with
  | none => rfl
  | some s =>
    obtain ⟨_,_,b⟩ := NativeWorkers.basis original
    exact (coverage _ _ _).mpr (fun e m _ _ => b.available_root (List.mem_map.mpr ⟨e,m,rfl⟩))

theorem Derived.host (h : Derived l p exports trusted summaries objects archive closed selection)
    (m : e ∈ exports) (host : e.host) (chosen : Requested selection e.symbol) :
    e.name ∈ l.workers.index.concrete := by
  cases selection with
  | none =>
    obtain ⟨_,_,b⟩ := NativeWorkers.basis h.prepared
    exact b.available_root (List.mem_map.mpr ⟨e,m,rfl⟩)
  | some s =>
    have available := ((checkHosts_iff _ _ _).mp h.hosts).1
    exact (coverage _ _ _).mp available e m host ((wanted_iff).mpr chosen)

def divide (w : Workers) (c : Convention) (exports : List Export) :=
  divideHosts w (deps w) c exports

def Separate (w : Workers) (c : Convention) (exports : List Export) (objects : Links) (closed : Bool) (n : String) (q : CheckedProc) :=
  let (values,others) := divide w c exports
  Objects.Separate w.byName w.index.definitions (w.index.published ++ w.unlisted exports (headers w exports) ++ others.map w.exportRoot)
    (values.map w.exportRoot) objects closed (deps w) n q

/-- A slice retains previous object boundaries that still resolve. Full
    planning chooses among materialized workers using caller ownership. -/
def Candidate (w : Workers) (c : Convention) (exports : List Export) (objects : Links) (closed : Bool) (s : Option Selection) (name : String) :=
  ∃ q, w.byName[name]? = some q ∧ match s with
    | none => name ∈ w.index.definitions ∧ Separate w c exports objects closed name q
    | some s => name ∈ s.boundaries

theorem initial_iff (covered : ∀ n ∈ w.index.definitions, ∃ q, w.byName[n]? = some q) :
    n ∈ initial w c exports objects closed selection ↔ Candidate w c exports objects closed selection n := by
  cases selection with
  | some s =>
    simp [initial,candidates,Candidate,Std.HashMap.contains_eq_isSome_getElem?,Option.isSome_iff_exists,and_comm]
  | none =>
    let exported := w.index.published ++ w.unlisted exports (headers w exports) ++ (divide w c exports).2.map w.exportRoot
    let values := (divide w c exports).1.map w.exportRoot
    change n ∈ objectRoots w.byName w.index.definitions exported values (deps w) objects closed ↔ _
    constructor
    · intro hit
      obtain ⟨q,found⟩ := covered n (List.mem_filter.mp hit).1
      exact ⟨q,found,(Objects.objectRoots_exact found).mp hit⟩
    · rintro ⟨q,found,needed⟩
      exact (Objects.objectRoots_exact found).mpr needed

namespace Derived
variable (h : Derived l p exports trusted summaries objects archive closed selection)
include h

theorem sources : ∃ localGraph providers, NativeWorkers.Basis p (rootsFor selection exports) trusted archive
    l.workers localGraph providers := NativeWorkers.basis h.prepared

theorem grants : Exports.Authorized l.workers.graph trusted :=
  let ⟨_,_,w⟩ := h.sources; w.grants

theorem reads : n ∈ l.workers.reads ↔
    ∃ i, Instances.Needed p ((rootsFor selection exports).map Instances.concrete) i ∧ i.name = n :=
  let ⟨_,_,w⟩ := h.sources; w.reads_iff

theorem entry (m : name ∈ rootsFor selection exports) :
    ∃ q body, p.findProc? name = some q ∧
      l.workers.root name = workerSymbol p.records q (Instances.concrete name) ∧ l.workers.byName[l.workers.root name]? = some body := by
  obtain ⟨_,_,w⟩ := h.sources
  obtain ⟨q,body,original,symbol,_,resolved⟩ := w.root m
  exact ⟨q,body,original,symbol,resolved⟩

theorem proposed : n ∈ initial l.workers l.convention exports objects closed selection ↔
    Candidate l.workers l.convention exports objects closed selection n := by
  obtain ⟨_,_,w⟩ := h.sources
  exact initial_iff (fun _ => w.definition)

theorem boundary : n ∈ l.boundaries ↔ Candidate l.workers l.convention exports objects closed selection n := by
  rw [h.boundaries,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem,h.proposed]

theorem selected : n ∈ l.entries ↔ Candidate l.workers l.convention exports objects closed selection n ∧ Requested selection n := by
  rw [h.entries,List.mem_filter,h.proposed,h.mask,wanted_iff]

theorem installed (m : n ∈ l.entries) : ∃ q, l.workers.graph.findProc? n = some q := by
  obtain ⟨⟨q,found,_⟩,_⟩ := h.selected.mp m
  obtain ⟨_,_,w⟩ := h.sources
  exact ⟨q,by simpa [w.lookup,Typing.Contracts.indexed] using found⟩

theorem node {info : Node} : (n,info) ∈ l.nodes ↔ ∃ q ∈ l.workers.graph.procs, q.decl.name = n ∧
    describe l.workers (Layout.editors l.workers) (flags l.workers) closed (hostOnly closed exports archive) q l.convention.headers (l.images[q.decl.name]?.any (·.complete)) = info := by
  simp [h.nodes,describeNodes]

theorem required : n ∈ l.convention.bankRoots ↔ BankRoots.Required l.nodes
    (BankRoots.sources l.workers objects) (hostOnly closed exports archive) selection n := h.convention.required n

theorem fresh : l.convention.fresh n ↔ hostOnly closed exports archive ∧ n ∉ l.convention.bankRoots := by
  rw [h.convention.fresh,h.required]

theorem banked : l.convention.banked n ↔
    (hostOnly closed exports archive = false ∨ n ∈ l.convention.bankRoots) ∧ Environment.Requires l.workers.graph n 0 := by
  rw [h.convention.banked,h.required,flags,Environment.environment_iff]

theorem runtime : l.convention.runtime n ↔
    ((hostOnly closed exports archive = false ∨ n ∈ l.convention.bankRoots) ∧ Environment.Requires l.workers.graph n 0) ∨
    Environment.Requires l.workers.graph n 3 := by
  rw [h.convention.runtime,h.required,flags,Environment.environment_iff,Environment.environment_iff]

theorem flags_exact : (l.facts.read n).flags.testBit bit ↔ Environment.Requires l.workers.graph n bit := by
  obtain ⟨_,_,get⟩ := h.facts
  rw [(get n).flags,flags,Environment.environment_iff]

/-- A separately compiled worker exposes precisely the transitive
    permissions and environment requirements of its selected body. -/
theorem ordered {w : LinkedCall} (defined : suppliedLeaf l.workers.graph.records l.workers.byName[n]!.decl = none)
    (emit : (l.facts.read n).body.decl.nativeLeaf = some (.linked w)) : Grants.Ordered w.grants := by
  obtain ⟨_,_,get⟩ := h.facts
  obtain ⟨abi,auth,shape⟩ := (get n).defined defined
  rw [shape] at emit
  cases emit
  change Grants.Ordered abi.grants
  rw [auth.grants]
  exact Grants.ordered _

theorem linked (defined : suppliedLeaf l.workers.graph.records l.workers.byName[n]!.decl = none) :
    ∃ abi, (l.facts.read n).body = Body.pack (opaqueBody l.workers.byName[n]! abi) ∧ abi.symbol = n ∧
      (∀ k, k ∈ abi.grants ↔ Grants.Requires l.workers.graph n k) ∧ abi.grants ⊆ trusted ∧
      (abi.fp ↔ Environment.Requires l.workers.graph n 1) ∧
      (abi.clobbersFP ↔ Environment.Requires l.workers.graph n 4) ∧
      (abi.parallel ↔ Environment.Requires l.workers.graph n 2) ∧ abi.banks = l.convention.banked n := by
  obtain ⟨table,read,get⟩ := h.facts
  obtain ⟨abi,auth,shape⟩ := (get n).defined defined
  refine ⟨abi,shape,auth.symbol,fun k => ?_,?_,?_,?_,?_,auth.banks⟩
  · rw [auth.grants,Grants.ordered_mem,Grants.originGrants_iff read]
  · obtain ⟨_,same,ok⟩ := Grants.authorized h.grants
    cases Except.ok.inj (same.symm.trans read)
    rw [auth.grants]
    exact fun {_} hit => ok n ((Grants.ordered_mem _).mp hit)
  · rw [auth.fp,flags,Environment.environment_iff]
  · rw [auth.clobbersFP,flags,Environment.environment_iff]
  · rw [auth.parallel,flags,Environment.environment_iff]

end Derived

theorem referenced (h : Derived l p exports trusted summaries objects archive closed none)
    (m : n ∈ l.workers.index.definitions) (provided : objects.isEmpty = false)
    (ref : Objects.Reference l.workers.byName (.ofList l.workers.index.definitions) objects n) :
    n ∈ l.entries := by
  obtain ⟨_,_,w⟩ := h.sources
  obtain ⟨q,found⟩ := w.definition m
  exact h.selected.mpr ⟨⟨q,found,m,.inr (.inl ⟨provided,ref⟩)⟩,True.intro⟩

def ProtocolFree (q : CheckedProc) := q.decl.capabilities.used = false ∧
  ∀ op yes no, IR.Instruction.step (.protocol op) yes no ∉ q.code.toList

def protocol (ins : Instr) := ins matches .step (.protocol _) ..

private theorem protocol_iff (ins : Instr) : protocol ins ↔ ∃ op yes no, ins = .step (.protocol op) yes no := by
  unfold protocol
  split <;> simp_all

theorem free_iff (q : CheckedProc) :
    (q.decl.capabilities.used || q.code.any protocol) = false ↔ ProtocolFree q := by
  simp [ProtocolFree,←Array.any_toList,List.any_eq_false,←Bool.not_eq_true,protocol_iff]
  intro _
  exact ⟨fun ok op yes no hit => ok _ hit op yes no rfl,fun ok _ hit op yes no eq => ok op yes no (eq ▸ hit)⟩

theorem callable_iff (g : Checked) : Capabilities.checkCallable g = .ok () ↔ ∀ q ∈ g.procs, ProtocolFree q := by
  let check := fun (q : CheckedProc) => q.decl.capabilities.used || q.code.any protocol
  have safe (q : CheckedProc) : check q = false ↔ ProtocolFree q := free_iff q
  change (if g.procs.any check then Except.error _ else .ok ()) = .ok () ↔ _
  simp [List.any_eq_false,safe]

def hostRoots (w : Workers) (exports : List Export) :=
  w.presentHosts exports

private theorem impossible (h : Instances.Needed graph [] i) : False := by
  induction h with
  | root m => cases m
  | call _ _ ih => exact ih

/-- For a mixed host-and-archive request, the host restriction follows
    precisely those instances reachable from the host's public roots. -/
theorem Derived.callable (h : Derived l p exports trusted summaries objects archive closed selection)
    (needed : Instances.Needed l.workers.graph (hostRoots l.workers exports) i)
    (found : l.workers.graph.findProc? i.name = some q) : ProtocolFree q := by
  have hosts := ((checkHosts_iff _ _ _).mp h.hosts).2
  simp only [Workers.checkHosts,Workers.missingHost,Option.bind_none,pure_bind] at hosts
  let graph := l.workers.graph
  by_cases all : exports.all (·.host)
  · simp only [all,↓reduceIte] at hosts
    exact (callable_iff _).mp hosts q (List.mem_of_find?_eq_some (Checked.findProc?_eq _ _ ▸ found))
  by_cases some_ : exports.any (·.host)
  · simp only [all,some_,Bool.false_eq_true,↓reduceIte] at hosts
    obtain ⟨reachable,ran,ok⟩ := Result.bind_ok hosts
    have mem := (Instances.covers ran).needed needed
    obtain ⟨_,_,w⟩ := h.sources
    have index : l.workers.byName[i.name]? = some q := by rw [w.lookup,Typing.Contracts.indexed,found]
    apply (callable_iff _).mp ok q
    refine List.mem_map.mpr ⟨i,mem,?_⟩
    simp [Std.HashMap.getElem!_eq_get!_getElem?,index]
  · have none_ : hostRoots l.workers exports = [] := by
      unfold hostRoots Workers.presentHosts
      apply List.filterMap_eq_nil_iff.mpr
      intro e m
      have flag := List.any_eq_false.mp (Bool.eq_false_iff.mpr some_) e m
      simp [flag]
    exact (impossible (none_ ▸ needed)).elim

end ViveProofs.Packages.Layout
