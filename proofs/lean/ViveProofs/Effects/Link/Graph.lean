-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Headings
import ViveProofs.Effects.Link
import ViveProofs.Parser.Capture.Admission

namespace ViveProofs.Effects.Link
open Vive.Surface
open ViveProofs.Parser.Declarations (namesOf)

theorem distinct_owner {α β : Type} {x y : α} {k : β} (emit : α → List β) (xs : List α) (clean : (xs.flatMap emit).Nodup)
    (left : x ∈ xs) (right : y ∈ xs) (a : k ∈ emit x) (b : k ∈ emit y) : x = y := by
  induction xs with
  | nil => cases left
  | cons head tail ih =>
    obtain ⟨_,more,apart⟩ := List.pairwise_append.mp (show (emit head ++ tail.flatMap emit).Nodup from clean)
    rcases List.mem_cons.mp left with rfl | lx <;> rcases List.mem_cons.mp right with rfl | ry
    · rfl
    · exact (apart _ a _ (List.mem_flatMap.mpr ⟨_,ry,b⟩) rfl).elim
    · exact (apart _ b _ (List.mem_flatMap.mpr ⟨_,lx,a⟩) rfl).elim
    · exact ih more lx ry

theorem unique_key {α β : Type} {a b : α} (key : α → β) (xs : List α) (distinct : (xs.map key).Nodup)
    (left : a ∈ xs) (right : b ∈ xs) (eq : key a = key b) : a = b := by
  rw [List.map_eq_flatMap] at distinct
  exact distinct_owner _ xs distinct left right (k := key a) (by simp) (by simp [eq])

private theorem same_unit {xs : Array UnitSource} (distinct : (ViveProofs.Parser.Capture.names xs).Nodup)
    (x : u ∈ xs) (y : v ∈ xs) (eq : u.parsed.name.text = v.parsed.name.text) : u = v :=
  unique_key _ _ distinct (Array.mem_toList.mpr x) (Array.mem_toList.mpr y) eq

private theorem claimed (label : t ∈ symbols d) : t.text ∈ namesOf d := by
  cases shape : d.value <;> simp [symbols,shape] at label
  all_goals simp [namesOf,Vive.Surface.Parser.entries,shape,label]
  exact ⟨t,label,rfl⟩

/-- Local duplicate rejection covers both the function's name and
    each member of a grouped getter projection. Module identifiers
    disambiguate the remaining symbols across the graph. -/
theorem ModuleNames.unique {g : ModuleGraph} (distinct : (ViveProofs.Parser.Capture.names g.modules).Nodup)
    (names : ModuleNames u.parsed) (here : u ∈ g.modules) (mem : d ∈ u.parsed.declarations)
    (source : d.value = .function fn) : Unique g u d := by
  intro v seen e hit t label same
  obtain ⟨owner,name⟩ := Symbols.unique names.path (names.heading _ mem _ source).1 same
  cases same_unit distinct seen here owner
  have choose : d.name ∈ symbols d := by simp [symbols,source]
  have key : d.name.text ∈ namesOf e := by rw [←name]; exact claimed label
  exact ⟨rfl,distinct_owner namesOf _ (List.nodup_cons.mp names.distinct).2 (Array.mem_toList.mpr hit)
    (Array.mem_toList.mpr mem) key (claimed choose)⟩

theorem ModuleNames.procedure {g : ModuleGraph} (names : ModuleNames u.parsed)
    (distinct : (ViveProofs.Parser.Capture.names g.modules).Nodup)
    (here : u ∈ g.modules) (mem : d ∈ u.parsed.declarations) (source : d.value = .function fn)
    (ordinary : fn.typeParameters.isEmpty) : Procedure g u d fn :=
  ⟨here,mem,source,ordinary,names.unique distinct here mem source⟩

theorem mixed_names (doc : ViveProofs.Parser.Modules.Document label text file m p) : ModuleNames m := by
  obtain ⟨_,_,_,plain,route,eq⟩ := doc.name
  refine ⟨eq ▸ path_clean route plain,doc.distinct,?_⟩
  intro d mem
  obtain ⟨_,_,_,_,span,read⟩ := doc.member mem
  exact item_heading read (ViveProofs.Parser.Declarations.start_plain.span span)

theorem restored_names (read : ModuleGraph.restore c docs = .ok g) (here : u ∈ g.modules) : ModuleNames u.parsed :=
  mixed_names (ViveProofs.Parser.Capture.restore_document read here).2

/-- Input facts about declarations before linking. -/
structure GraphNames (g : ModuleGraph) : Prop where
  distinct : (ViveProofs.Parser.Capture.names g.modules).Nodup
  units : ∀ u ∈ g.modules, ModuleNames u.parsed

theorem restored_graph_names (read : ModuleGraph.restore c docs = .ok g) : GraphNames g :=
  ⟨(ViveProofs.Parser.Capture.restore_provenance read).namesUnique,
    fun _ here => restored_names read here⟩

theorem GraphNames.procedure {g : ModuleGraph} (names : GraphNames g) (unit : u ∈ g.modules)
    (mem : d ∈ u.parsed.declarations) (value : d.value = .function f) (closed : f.typeParameters.isEmpty) :
    Procedure g u d f := (names.units u unit).procedure names.distinct unit mem value closed

theorem Annotation.form (a : Annotation g leaf effects) (names : GraphNames g) : Mask (mask effects) := by
  cases a with
  | procedure unit mem source => exact ((names.units _ unit).heading _ mem _ source).2
  | getter => exact .inl rfl

/-- The reported array uses the exact located token names of the
    bound, including a bound inherited from a forwarded terminal. -/
theorem Published.exact (h : Published g provider opts u d raw m row f) (src : Procedure g u d raw) (names : GraphNames g)
    (bound : d.isPublic ∨ f.effects.isSome) : row.effects = mask f.effects := by
  rw [h.bound bound]
  apply mask_grants
  by_cases route : Symbols.forwarding raw
  · obtain ⟨_,_,_,target,_,_,_,_,_,inherited,origin⟩ := (h.alias route).terminal
    rw [inherited.2]
    exact origin.form names
  · rw [h.direct ((Symbols.terminal raw).mpr route)]
    exact ((names.units _ src.unit).heading _ src.source _ src.value).2

/-- Every non-template procedure of a graph with parsed names has
    the linked row and bound identified by its original source site. -/
theorem GraphNames.effects (names : GraphNames g) (ok : Frontend.admit g provider opts = .ok front)
    (ordinary : front.operations = none) (unit : u ∈ g.modules)
    (mem : d ∈ u.parsed.declarations) (value : d.value = .function src) (closed : src.typeParameters.isEmpty) :
    ∃ row fn, Published g provider opts u d src front.checked row fn ∧
      (d.isPublic ∨ fn.effects.isSome → row.effects = mask fn.effects) := by
  have proc := names.procedure unit mem value closed
  obtain ⟨row,fn,h⟩ := publish ok ordinary proc
  exact ⟨row,fn,h,h.exact proc names⟩

/-- The authored token list of a public parent contains exactly
    the singleton spawn grant, including scopes in skipped branches. -/
theorem GraphNames.scope (names : GraphNames g) (ok : Frontend.admit g provider opts = .ok front)
    (ordinary : front.operations = none) (unit : u ∈ g.modules)
    (mem : d ∈ u.parsed.declarations) (value : d.value = .function src) (closed : src.typeParameters.isEmpty)
    (pub : d.isPublic) (site : Generation.InBody src.body) : mask src.effects = #["spawn"] := by
  have grant := source_scope ok ordinary (names.procedure unit mem value closed) pub site
  rcases ((names.units _ unit).heading _ mem _ value).2 with no|yes
  · simp [no] at grant
  · exact yes

end ViveProofs.Effects.Link
