-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Inputs

/-! Exact replay of a native worker from local receipts and
    conventions even when its surrounding graph changes. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package Vive.Analysis.Reachable

structure Policy (l r : Placement) (root : String) : Prop where
  frames : l.framesFor root = r.framesFor root
  fresh : l.convention.fresh root = r.convention.fresh root
  flags : l.convention.flags.getD root 0 = r.convention.flags.getD root 0
  runtime : l.convention.runtime root = r.convention.runtime root

variable {l r : Placement} {o : RecipeOptions} {u : UnitReads} {root : String} {v : Recipe}

/-- When source workers share literal tables, each boundary read
    contributes only the provider's table shape. -/
structure Tables (l r : Placement) (o : RecipeOptions) (u : UnitReads) : Prop where
  mode : (o.inlineCalls && l.convention.hostOnly) = (o.inlineCalls && r.convention.hostOnly)
  shapes : (o.inlineCalls && l.convention.hostOnly) →
    ∀ n ∈ u.boundaries, (l.facts.read n).literal? = (r.facts.read n).literal?

theorem Tables.plain (off : o.optimize = false) : Tables l r o u := by
  constructor <;> simp [RecipeOptions.inlineCalls,off]

private theorem filterMap_eq {xs : List α} {f g : α → Option β} (agree : ∀ a ∈ xs, f a = g a) :
    xs.filterMap f = xs.filterMap g := by
  simpa only [List.filterMap_map] using congrArg (List.filterMap id) (List.map_congr_left agree)

private theorem frameReads (cert : WorkerRecipe.Certificate l o root v u order)
    (inputs : Inputs l r u) (op : Optimization l r o root u) :
    let direct := (if o.optimize then l.sourceLinks o.separate root u.boundaries else (none,[])).2
    l.frameUses v.bodies direct = r.frameUses v.bodies direct := by
  by_cases on : o.optimize
  · simp only [on,↓reduceIte]
    let direct := (l.sourceLinks o.separate root u.boundaries).2
    have read : direct ⊆ u.boundaries := by
      unfold direct Placement.sourceLinks
      split
      · simp
      · exact fun _ h => (List.mem_filter.mp h).1
    have targets : direct.filterMap l.frameTarget? = direct.filterMap r.frameTarget? := by
      apply filterMap_eq
      intro n hit
      unfold Placement.frameTarget?
      rw [(Prod.mk.inj (inputs.contacts n (read hit))).1]
    change l.frameUses v.bodies direct = r.frameUses v.bodies direct
    unfold Placement.frameUses
    rw [←targets]
    dsimp only
    split
    · rfl
    · rename_i h
      let lookup := Std.HashMap.ofList (direct.filterMap l.frameTarget?)
      have callers : v.bodies.filterMap (l.frameCaller? lookup) = v.bodies.filterMap (r.frameCaller? lookup) := by
        apply filterMap_eq
        intro b hit
        rw [cert.bodies,List.map_map] at hit
        obtain ⟨n,here,rfl⟩ := List.mem_map.mp hit
        exact op.frames on (Bool.eq_false_iff.mpr h) n ((cert.closure.exact n).mp here)
      rw [callers]
  · simp [on,Placement.frameUses]

theorem Tables.reads (same : Tables l r o u) (inputs : Inputs l r u)
    (used : contacts ⊆ u.boundaries) (own : ∀ n ∈ member, n ∈ u.bodies) :
    l.literalReads o contacts member = r.literalReads o contacts member := by
  unfold Placement.literalReads
  rw [←same.mode]
  by_cases on : o.inlineCalls && l.convention.hostOnly
  · have all : contacts.filterMap (fun n => (l.facts.read n).literal?.map (n,·)) =
        contacts.filterMap (fun n => (r.facts.read n).literal?.map (n,·)) := by
      exact filterMap_eq fun n hit => congrArg (Option.map (n,·)) (same.shapes on n (used hit))
    simp only [on,all]
    cases member with
    | none => rfl
    | some n =>
      have body := inputs.bodies n (own n rfl)
      have decl : l.workers.byName[n]!.decl = r.workers.byName[n]!.decl := declaration body
      have code : l.workers.byName[n]!.code = r.workers.byName[n]!.code := congrArg Body.code body
      simp only [literalWorker?,decl,code]
  · simp [on]

private def gather (l : Placement) (o : RecipeOptions) (root : String) :=
  l.gather o (WorkerRecipe.copies l o root) (WorkerRecipe.examined l o root) root

private theorem contents (ok : gather l o root = .ok rows) (cert : WorkerRecipe.Certificate l o root v u order)
    (context : Context l r) (inputs : Inputs l r u) (op : Optimization l r o root u) : gather r o root = .ok rows := by
  have reads : WorkerRecipe.examined l o root = WorkerRecipe.examined r o root := op.inspected
  obtain ⟨_,_,paths,_⟩ := Contents.gathered ok
  unfold gather Placement.gather gatherParts
  rw [←reads]
  exact foldFromRoots_replay ok fun n hit => (inspected cert ((paths _).mp hit) context inputs op).symm

theorem root_read (original : buildWorker l o root = .ok (v,u)) : root ∈ u.bodies := by
  obtain ⟨_,cert⟩ := WorkerRecipe.built original
  rcases needed cert (.root : WorkerRecipe.Needed l o root root) with ⟨cut,_⟩|⟨_,seen⟩
  · exact (cut.1 rfl).elim
  · exact seen

theorem worker (original : buildWorker l o root = .ok (v,u)) (context : Context l r) (inputs : Inputs l r u)
    (policy : Policy l r root) (op : Optimization l r o root u) (tables : Tables l r o u) :
    buildWorker r o root = .ok (v,u) := by
  obtain ⟨_,cert⟩ := WorkerRecipe.built original
  obtain ⟨rows,hit,done⟩ := Result.bind_ok original
  obtain ⟨_,_,then_⟩ := Result.bind_ok done
  obtain ⟨names,scan,assigned⟩ := Result.bind_ok then_
  change l.initializerNames rows.value.tables = .ok names at scan
  have observed : names ⊆ u.bodies := by
    have read := congrArg (fun row => row.2.bodies) (Except.ok.inj assigned)
    change (rows.value.reads.insertMany names).toList = u.bodies at read
    intro n mem
    simp [←read,Std.HashSet.mem_insertMany_list,mem]
  have nextScan : r.initializerNames rows.value.tables = .ok names := by
    rw [WorkerRecipe.tableNames] at scan ⊢
    apply reachableFromRoots_transport scan
    intro n mem _ hit
    have same := inputs.callees context (inputs.bodies _ (observed mem)) (keys_body (observed mem))
    unfold source at same
    unfold WorkerRecipe.tableCalls at hit ⊢
    rw [←same]
    exact hit
  have initializer : l.initializers? names = r.initializers? names := by
    have data : names.map (packed l) = names.map (packed r) :=
      List.map_congr_left fun n mem => inputs.bodies n (observed mem)
    unfold packed source at data
    unfold Placement.initializers? Placement.catalog
    rw [data,context.records]
  have used : rows.value.contacts.toList = u.boundaries :=
    congrArg (fun row => row.2.boundaries) (Except.ok.inj assigned)
  have lookup := tables.reads inputs (contacts := rows.value.contacts.toList) (member := some root)
    (by simp [used]) (by simpa using root_read original)
  change gather l o root = .ok rows at hit
  have next := contents hit cert context inputs op
  obtain ⟨_,_,seen,_⟩ := Contents.gathered hit
  have rowsEq := residents (f := rows.members.contains) inputs.residents (fun n coll => by
    have selected := (seen n).mp (Std.HashSet.mem_iff_contains.mpr coll)
    rcases needed cert selected with ⟨_,got⟩|⟨_,got⟩
    · exact keys_read (.inr got)
    · exact keys_read (.inl got))
  unfold gather WorkerRecipe.copies WorkerRecipe.examined at hit next
  have prices : (l.copies o.optimize root).2.prices = (r.copies o.optimize root).2.prices := congrArg ImportReads.prices op.inspected
  have decl : l.workers.byName[root]!.decl = r.workers.byName[root]!.decl :=
    congrArg Body.decl (inputs.bodies root (root_read original))
  have links (calls : List String) :
      (if o.optimize then l.sourceLinks o.separate root calls else (none,[])) =
      (if o.optimize then r.sourceLinks o.separate root calls else (none,[])) := by
    split
    · rw [op.links (by assumption)]
    · rfl
  have bodies : rows.value.bodies.toList = v.bodies :=
    congrArg (fun row => row.1.bodies) (Except.ok.inj assigned)
  have images : l.rowImages rows.value.bodies.toList = r.rowImages rows.value.bodies.toList := by
    rw [bodies]
    apply inputs.rowImages
    intro b mem
    obtain ⟨n,site,choice⟩ := cert.body.mp mem
    rcases needed cert site with ⟨cut,read⟩ | ⟨cut,read⟩
    · rcases choice with ⟨_,eq⟩ | ⟨no,_⟩
      · exact .inr ⟨n,read,by rw [eq]⟩
      · contradiction
    · rcases choice with ⟨no,_⟩ | ⟨_,rfl⟩
      · contradiction
      left
      change (Contents.localBody l o root n).decl.name ∈ keys l u
      rw [(BodyGrants.localBody _ _ _ _).name]
      exact keys_body read
  have part := inspected cert .root context inputs op
  unfold WorkerRecipe.part WorkerRecipe.copies at part
  have frames := frameReads cert inputs op
  dsimp only at frames
  rw [←used,←bodies,links] at frames
  rw [←original]
  unfold buildWorker workerFrom
  dsimp only
  simp only [hit,next,scan,nextScan,initializer,prices,part,links,frames,lookup,images,context.includes,context.records,rowsEq,bind,Except.bind,policy.frames,policy.fresh,policy.flags,policy.runtime,decl,inputs.shared root (.inl (root_read original))]
  by_cases on : o.optimize
  · rw [op.localMode on]
  · simp only [RecipeOptions.inlineCalls, Bool.eq_false_iff.mpr on, Bool.false_and]

/-- In an unoptimized link, the returned unit receipt supplies the
    only worker names at which a declaration or boundary must agree. -/
theorem plain (original : buildWorker l o root = .ok (v,u)) (off : o.optimize = false)
    (context : Context l r) (inputs : Inputs l r u) (policy : Policy l r root) : buildWorker r o root = .ok (v,u) :=
  worker original context inputs policy (Optimization.plain off) (.plain off)

end ViveProofs.Packages.Receipts
