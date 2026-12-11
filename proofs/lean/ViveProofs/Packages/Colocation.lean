-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Runtime

/-! VC-017. Placement of a materialized worker in its host's
    translation unit. For a full plan the decision depends on the
    worker's uses, its store types and its bank convention. -/
namespace ViveProofs.Packages.Colocation
open Vive.Core Vive.Compiler.Package

variable {w : Workers} {c : Convention} {es : List Export} {e : Export}
  {n : String} {objects : Layout.Links} {closed : Bool} {q : CheckedProc}

def state (w : Workers) (n : String) := hostStateTypes w.graph.records w.byName[n]!.decl

def states (w : Workers) (es : List Export) := w.index.handles ++ (es.filter (·.host)).flatMap fun e => state w (w.exportRoot e)

def Independent (w : Workers) (es : List Export) (n : String) :=
  ∀ ty ∈ state w n, (states w es).count ty = 1

def Fits (w : Workers) (c : Convention) (es : List Export) (e : Export) :=
  let n := w.exportRoot e
  e.host ∧ ((if e.headerInline then c.headers.direct.getD n false else directEntry w.graph (Layout.deps w) w.byName[n]!) ∨
    (e.headerInline = false ∧ c.fresh n ∧ Independent w es n))

def Sole (w : Workers) (es : List Export) (objects : Layout.Links) (n : String) :=
  (es.map w.exportRoot).count n = 1 ∧ n ∉ w.index.published ∧ ¬Runtime.External w objects n ∧
    ¬∃ caller, Owners.Caller w.index.definitions (fun k => Layout.deps w w.byName[k]!) caller n

private def fits (w : Workers) (c : Convention) (es : List Export) (e : Export) :=
  let n := w.exportRoot e
  e.host && ((if e.headerInline then c.headers.direct.getD n false else directEntry w.graph (Layout.deps w) w.byName[n]!) ||
    (!e.headerInline && c.fresh n && (state w n).all ((hostCounts (states w es)).getD · 0 == 1)))

private theorem eligible : fits w c es e ↔ Fits w c es e := by
  simp [fits,Fits,Independent,List.all_eq_true,Objects.hostCounts_exact,and_assoc]

private theorem divide : Layout.divide w c es = es.partition (fits w c es) := rfl

theorem selected : e ∈ (Layout.divide w c es).1 ↔ e ∈ es ∧ Fits w c es e := by
  simp [divide,List.partition_eq_filter_filter,eligible]

theorem separate : e ∈ (Layout.divide w c es).2 ↔ e ∈ es ∧ ¬Fits w c es e := by
  simp [divide,List.partition_eq_filter_filter,←eligible]

private theorem counts (w : Workers) (c : Convention) (es : List Export) (n : String) :
    ((Layout.divide w c es).1.map w.exportRoot).count n + ((Layout.divide w c es).2.map w.exportRoot).count n =
      (es.map w.exportRoot).count n := by
  rw [divide,List.partition_eq_filter_filter]
  generalize fits w c es = pred
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases hit : pred e <;> simp [hit,List.count_cons] at * <;> omega

theorem separate_iff (m : e ∈ es) :
    ¬Layout.Separate w c es objects closed (w.exportRoot e) q ↔
      Fits w c es e ∧ Sole w es objects (w.exportRoot e) := by
  let n := w.exportRoot e
  let hosts := (Layout.divide w c es).1.map w.exportRoot
  let others := (Layout.divide w c es).2.map w.exportRoot
  have unlisted : n ∉ w.unlisted es (Layout.headers w es) := by
    have mem : n ∈ es.map w.exportRoot := List.mem_map.mpr ⟨e,m,rfl⟩
    unfold Workers.unlisted
    dsimp only
    split
    · simp
    · intro hit
      have excluded := (List.mem_filter.mp hit).2
      simp [Std.HashSet.contains_ofList,mem] at excluded
  let called := ∃ caller, Owners.Caller w.index.definitions (fun k => Layout.deps w w.byName[k]!) caller n
  have count : hosts.count n + others.count n = (es.map w.exportRoot).count n := counts w c es n
  by_cases use : Fits w c es e
  · have mem : n ∈ hosts := List.mem_map.mpr ⟨e,selected.mpr ⟨m,use⟩,rfl⟩
    have positive : hosts.count n > 0 := List.count_pos_iff.mpr mem
    have absent : n ∉ others ↔ others.count n = 0 := List.count_eq_zero.symm
    have eq : Layout.Separate w c es objects closed n q ↔ n ∈ w.index.published ∨ n ∈ others ∨
        Runtime.External w objects n ∨ hosts.count n > 1 ∨ (hosts.count n = 1 ∧ called) := by
      simp only [Layout.Separate,Objects.Separate,Runtime.External,List.mem_append,unlisted,or_false,or_assoc,hosts,others,called,
        show hosts.count n ≠ 0 from by omega,false_and,or_false]
    change ¬Layout.Separate w c es objects closed n q ↔ Fits w c es e ∧ Sole w es objects n
    rw [eq]
    simp only [use,true_and,Sole,not_or,absent]
    change (_ ∧ _ ∧ _ ∧ _ ∧ ¬(_ ∧ called)) ↔ (_ ∧ _ ∧ _ ∧ ¬called)
    constructor
    · rintro ⟨publish,other,ext,one,alone⟩
      exact ⟨by omega,publish,ext,fun has => alone ⟨by omega,has⟩⟩
    · rintro ⟨one,publish,ext,alone⟩
      exact ⟨publish,by omega,ext,by omega,fun has => alone has.2⟩
  · have mem : n ∈ others := List.mem_map.mpr ⟨e,separate.mpr ⟨m,use⟩,rfl⟩
    have yes : Layout.Separate w c es objects closed n q := Or.inl (List.mem_append_right _ mem)
    exact iff_of_false (fun h => h yes) (fun h => use h.1)

variable {l : Placement} {o : RecipeOptions}

/-- A host marked this way still fits when forwarding or other hosts change. -/
theorem ownsEntry_fits (h : HostRecipe.Certificate l o e r uses)
    (visible : e.host) (owned : uses.ownsEntry) : Fits l.workers l.convention es e := by
  have contents := h.contents
  by_cases live : l.hostDefinition e
  · rw [if_pos live] at contents
    obtain ⟨_,_,cert,_⟩ := contents
    simp only [Placement.hostDefinition,Bool.and_eq_true,Bool.not_eq_true'] at live
    rw [cert.ownsEntry] at owned
    simp only [Bool.and_eq_true,List.isEmpty_iff] at owned
    refine ⟨visible,.inr ⟨live.1.1,owned.1.2,?_⟩⟩
    have empty : state l.workers (l.workers.exportRoot e) = [] := owned.2
    simp [Independent,empty]
  · rw [if_neg live] at contents
    simp [contents.ownsEntry] at owned

def Alone (l : Placement) (es : List Export) (objects : Layout.Links) (e : Export) :=
  Fits l.workers l.convention es e ∧ Sole l.workers es objects (HostRecipe.root l e)

theorem boundary (h : Layout.Derived l p es trust summaries objects archive closed none) (m : e ∈ es) :
    HostRecipe.root l e ∈ l.boundaries ↔ HostRecipe.root l e ∈ l.workers.index.definitions ∧ ¬Alone l es objects e := by
  rw [h.boundary]
  constructor
  · rintro ⟨q,_,mem,sep⟩
    exact ⟨mem,fun yes => (separate_iff m).mpr yes sep⟩
  · rintro ⟨mem,not_⟩
    obtain ⟨_,_,src⟩ := h.sources
    obtain ⟨q,hit⟩ := src.definition mem
    exact ⟨q,hit,mem,Classical.byContradiction fun sep => not_ ((separate_iff m).mp sep)⟩

theorem worker (h : Plans.Certificate p es trust ⟨o,objects,archive,closed,none⟩ out l ws hs) (m : e ∈ es) :
    Plans.Worker out (HostRecipe.root l e) ↔ HostRecipe.root l e ∈ l.workers.index.definitions ∧ ¬Alone l es objects e := by
  rw [←boundary h.layout m,h.workers,h.layout.boundary]
  simp [Layout.Requested]

theorem definition (h : Layout.Derived l p es trust summaries objects archive closed none) (m : e ∈ es) :
    l.hostDefinition e ↔ e.headerInline = false ∧ (HostRecipe.procedure l (HostRecipe.root l e)).decl.nativeLeaf = none ∧
      (HostRecipe.root l e ∈ l.workers.index.definitions → Alone l es objects e) := by
  have decision := boundary h m
  simp only [HostRecipe.root,Std.HashSet.mem_iff_contains] at decision
  simp [Placement.hostDefinition,HostRecipe.procedure,HostRecipe.root,←Bool.not_eq_true,decision,and_assoc]
  intro _
  exact and_comm

private theorem read {u : UnitReads} {order : List String} (cert : WorkerRecipe.Certificate l o n r u order) :
    n ∈ u.bodies ∧ n ∉ u.boundaries := by
  refine ⟨(cert.reads n).mpr (.inr ⟨n,.root,?_⟩),fun m => ((cert.boundaries _).mp m).2.1 rfl⟩
  simp [Contents.Read,WorkerRecipe.part,Placement.part,Placement.partFrom]

def Local (l : Placement) (o : RecipeOptions) (n : String) (r : Recipe) (used : UnitReads) :=
  Body.pack (Contents.localBody l o n n) ∈ r.bodies ∧ n ∈ used.bodies ∧ n ∉ used.boundaries

def ViaObject (l : Placement) (n : String) (r : Recipe) (used : UnitReads) :=
  r.bodies = [(l.facts.read n).body] ∧ used.bodies = [] ∧ used.boundaries = [n]

/-- Full plan, materialized definition and normal host entry. Exactly
    one of the two translation units owns the worker's body. The host
    records a read of that body precisely for the colocated case. -/
theorem placement (h : Plans.Certificate p es trust ⟨o,objects,archive,closed,none⟩ out l ws hs)
    (m : e ∈ es) (public_ : e.host) (regular : e.headerInline = false)
    (materialized : HostRecipe.root l e ∈ l.workers.index.definitions)
    (defined : (HostRecipe.procedure l (HostRecipe.root l e)).decl.nativeLeaf = none) :
    ∃ r used, Products.Included out r used ∧ r.host ∧ r.symbol = e.symbol ∧
      ((Alone l es objects e ∧ Local l o (HostRecipe.root l e) r used ∧ ¬Plans.Worker out (HostRecipe.root l e)) ∨
      (¬Alone l es objects e ∧ ViaObject l (HostRecipe.root l e) r used ∧
        ∃ obj u, Products.Included out obj u ∧ obj.host = false ∧ obj.symbol = HostRecipe.root l e ∧
          Local l o (HostRecipe.root l e) obj u)) := by
  obtain ⟨r,used,inc,cert⟩ := h.units.host (h.host_request.mpr ⟨m,public_,True.intro⟩)
  refine ⟨r,used,inc,cert.host,cert.symbol,?_⟩
  have body := cert.contents
  by_cases alone : Alone l es objects e
  · have decision := (definition h.layout m).mpr ⟨regular,defined,fun _ => alone⟩
    simp only [decision,↓reduceIte] at body
    obtain ⟨_,_,unit,bodies,_⟩ := body
    exact .inl ⟨alone,⟨bodies.symm ▸ unit.own,read unit⟩,fun yes => ((worker h m).mp yes).2 alone⟩
  · have decision : ¬l.hostDefinition e := fun def_ => alone (((definition h.layout m).mp def_).2.2 materialized)
    have found := (worker h m).mpr ⟨materialized,alone⟩
    have shared := Std.HashSet.mem_iff_contains.mp ((boundary h.layout m).mpr ⟨materialized,alone⟩)
    simp only [decision,↓reduceIte] at body
    obtain ⟨obj,u,order,hit,unit⟩ := h.units.worker (h.worker_request.mp found)
    refine .inr ⟨alone,?_,obj,u,hit,unit.internal,unit.symbol,unit.own,read unit⟩
    have empty : r.inlineBodies = [] := by simpa [HostRecipe.Header,regular] using cert.header
    simp [empty,headerLinks,ViaObject,body.bodies,body.reads,body.boundaries,HostRecipe.wrapper,shared,regular]

end ViveProofs.Packages.Colocation
