-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Image
import ViveProofs.Packages.Receipts.Residents
import ViveProofs.Packages.BodyGrants.Identity
import ViveProofs.Packages.WorkerRecipe

/-! VC-017/019. Inputs to the construction of a single translation
    unit. Body reads and boundary reads carry different information. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package

def packed (l : Placement) (n : String) := Body.pack (source l n)

def contact (l : Placement) (n : String) := ((l.facts.read n).body,(l.facts.read n).effects)

def substituted (l : Placement) (o : RecipeOptions) (root n : String) :=
  let (q,imports) := Optimizer.ImportBody.atCalls l.importSources (source l n) (o.external (source l root).decl.origin)
    (if l.convention.hostOnly then literalWorker? else fun _ => none)
  (Body.pack q,imports)

structure Context (l r : Placement) : Prop where
  old : l.dependencies = Layout.deps l.workers
  new : r.dependencies = Layout.deps r.workers
  first : Quoted l
  next : Quoted r
  records : l.workers.graph.records = r.workers.graph.records

/-- Recipe metadata is indexed by the names in retained declarations.
    The inputs may use either a name directly or a name in an opaque body. -/
def ImageKey (l : Placement) (u : UnitReads) (name : String) :=
  name ∈ keys l u ∨ ∃ n ∈ u.boundaries, (l.facts.read n).body.decl.name = name

structure Inputs (l r : Placement) (u : UnitReads) : Prop where
  residents : kept l (keys l u) = kept r (keys l u)
  shared : ∀ n, n ∈ u.bodies ∨ n ∈ u.boundaries → l.boundaries.contains n = r.boundaries.contains n
  bodies : ∀ n ∈ u.bodies, packed l n = packed r n
  contacts : ∀ n ∈ u.boundaries, contact l n = contact r n
  images : ∀ n, ImageKey l u n → l.images[n]? = r.images[n]?

private theorem rowImages (l : Placement) (bodies : List Body) :
    l.rowImages bodies = bodies.filterMap (fun b => l.images[b.decl.name]?.map (b.decl.name,·)) := by
  unfold Placement.rowImages
  split
  · rename_i empty
    simp [Std.HashMap.getElem?_of_isEmpty empty]
  · rfl

theorem Inputs.rowImages {bodies : List Body} (s : Inputs l r u) (names : ∀ b ∈ bodies, ImageKey l u b.decl.name) :
    l.rowImages bodies = r.rowImages bodies := by
  rw [Receipts.rowImages,Receipts.rowImages]
  induction bodies with
  | nil => rfl
  | cons b tail ih =>
    simp only [List.filterMap_cons,s.images _ (names b (by simp)),ih (fun _ mem => names _ (by simp [mem]))]

/-- Wide direct calls consult the original checked procedure, retained
    positions and resident edit for each participating caller. -/
def FrameInputs (l r : Placement) (o : RecipeOptions) (root : String) (u : UnitReads) : Prop :=
  let targets := (l.sourceLinks o.separate root u.boundaries).2.filterMap l.frameTarget?
  targets.isEmpty = false → ∀ n, WorkerRecipe.Needed l o root n →
    let body := (WorkerRecipe.part l o root n).body
    let lookup := Std.HashMap.ofList targets
    l.frameCaller? lookup body = r.frameCaller? lookup body

structure Optimization (l r : Placement) (o : RecipeOptions) (root : String) (u : UnitReads) : Prop where
  links : o.optimize → l.sourceLinks o.separate root = r.sourceLinks o.separate root
  frames : o.optimize → FrameInputs l r o root u
  localMode : o.optimize → l.localImports root = r.localImports root
  copies : ∀ n, n ∈ u.bodies ∨ n ∈ u.boundaries →
    (!(WorkerRecipe.copies l o root).contains n || o.external l.workers.byName[root]!.decl.origin l.workers.byName[n]!) =
      (!(WorkerRecipe.copies r o root).contains n || o.external r.workers.byName[root]!.decl.origin r.workers.byName[n]!)
  inspected : WorkerRecipe.examined l o root = WorkerRecipe.examined r o root
  calls : o.inlineCalls → ∀ n ∈ u.bodies, substituted l o root n = substituted r o root n

variable {l r : Placement} {o : RecipeOptions} {u : UnitReads} {root n : String} {a b : CheckedProc}

theorem Context.layouts (h : Layout.Derived l p es trust sums objects archive closed selection)
    (k : Layout.Derived r p' es' trust' sums' objects' archive' closed' selection')
    (records : l.workers.graph.records = r.workers.graph.records) : Context l r :=
  ⟨h.deps,k.deps,quoted h,quoted k,records⟩

theorem Optimization.plain (off : o.optimize = false) : Optimization l r o root u := by
  constructor
  · simp [off]
  · simp [off]
  · simp [off]
  · simp [WorkerRecipe.copies,Placement.copies,off]
  · simp [WorkerRecipe.examined,Placement.copies,off]
  · simp [RecipeOptions.inlineCalls,off]

theorem declaration (same : Body.pack a = Body.pack b) : a.decl = b.decl := congrArg Body.decl same

theorem Inputs.types (h : Inputs l r u) (ctx : Context l r) (read : n ∈ u.bodies ∨ n ∈ u.boundaries) :
    formals (source l n).decl = formals (source r n).decl := by
  rcases read with used|used
  · rw [declaration (h.bodies n used)]
  · have ⟨body,_⟩ := Prod.mk.inj (h.contacts n used)
    rw [←ctx.first,←ctx.next,body]

theorem Inputs.arguments (h : Inputs l r u) (ctx : Context l r) (read : n ∈ u.bodies ∨ n ∈ u.boundaries) :
    byteInput l n = byteInput r n ∧ owner l n = owner r n := formals_eq (h.types ctx read)

theorem sites (same : Body.pack a = Body.pack b) : a.callSites = b.callSites := by
  have one := Image.sites a a.graph.calls
  have two := Image.sites b a.graph.calls
  change ((Body.pack a).open _).callSites = _ at one
  rw [same] at one
  exact one.symm.trans two

theorem Inputs.callees (h : Inputs l r u) (ctx : Context l r) (same : Body.pack a = Body.pack b)
    (known : a.decl.name ∈ keys l u) : l.dependencies a = r.dependencies b := by
  rw [ctx.old,ctx.new]
  simp only [Layout.deps,dependencies,withResident,calls,←declaration same,sites same,target h.residents known]

theorem Context.includes (h : Context l r) : recordsFor l.workers.graph types = recordsFor r.workers.graph types := by
  unfold recordsFor
  rw [Native.reachableTypes_congr h.records,h.records]

private def observed (l : Placement) (o : RecipeOptions) (root n : String) :=
  let (q,imports) := Contents.included l o root (source l n)
  (Body.pack q,imports)

theorem Optimization.opened (op : Optimization l r o root u) (same : Inputs l r u) (seen : n ∈ u.bodies) :
    Body.pack (Contents.localBody l o root n) = Body.pack (Contents.localBody r o root n) ∧
      (Contents.included l o root (source l n)).2 = (Contents.included r o root (source r n)).2 := by
  have eq : observed l o root n = observed r o root n := by
    unfold observed Contents.included
    by_cases run : o.optimize && o.debugDirs?.isNone
    · simp only [run,↓reduceIte]
      exact op.calls run n seen
    · simp only [run,Bool.false_eq_true,↓reduceIte]
      exact congrArg (fun q : Body => (q,([] : List String))) (same.bodies n seen)
  exact Prod.mk.inj eq

def supplied (o : RecipeOptions) (body : Body) (count : Nat) :=
  match body.decl.nativeLeaf with
  | some (.linked w) => some ((o.summaries[w.symbol]?).getD (CallSummary.unknown count))
  | _ => none

def watch (l : Placement) (o : RecipeOptions) (root n : String) :=
  (o.inlineCalls && byteInput l n &&
    ((source l n).decl.linkageOrigin.isSome || !o.external (source l root).decl.origin (source l n))) ||
  (o.optimize && l.localImports root && (source l n).decl.cold)

def hidden (l : Placement) (o : RecipeOptions) (root n : String) : Part :=
  ⟨n,(l.facts.read n).body,[],some (l.facts.read n).effects,.signature (watch l o root n)⟩

def localRow (l : Placement) (o : RecipeOptions) (root n : String) : Part :=
  let q := Contents.localBody l o root n
  let imports := (Contents.included l o root (source l n)).2
  ⟨n,Body.pack q,l.dependencies q,supplied o (Body.pack q) (source l n).decl.args.length,
    .definition (n != root && l.boundaries.contains n) imports⟩

theorem shape : WorkerRecipe.part l o root n =
    if n != root && l.boundaries.contains n && (!(WorkerRecipe.copies l o root).contains n || o.external l.workers.byName[root]!.decl.origin l.workers.byName[n]!) then
      hidden l o root n else localRow l o root n := by
  unfold WorkerRecipe.part Placement.part Placement.partFrom
  dsimp only
  split <;> rfl

theorem cut_iff : (n != root && l.boundaries.contains n && (!(WorkerRecipe.copies l o root).contains n || o.external l.workers.byName[root]!.decl.origin l.workers.byName[n]!)) ↔
    WorkerRecipe.Cut l o root n := by simp [WorkerRecipe.Cut,Contents.Cut,Std.HashSet.mem_iff_contains,and_assoc]

private theorem present (h : ¬WorkerRecipe.Cut l o root n) : Contents.Read (WorkerRecipe.part l o root n) n := by
  simp only [shape,cut_iff,h,↓reduceIte]
  exact .inl rfl

theorem needed (cert : WorkerRecipe.Certificate l o root v u order) (site : WorkerRecipe.Needed l o root n) :
    (WorkerRecipe.Cut l o root n ∧ n ∈ u.boundaries) ∨ (¬WorkerRecipe.Cut l o root n ∧ n ∈ u.bodies) := by
  by_cases cut : WorkerRecipe.Cut l o root n
  · exact .inl ⟨cut,(cert.boundaries _).mpr ⟨site,cut⟩⟩
  · exact .inr ⟨cut,(cert.reads _).mpr (.inr ⟨n,site,present cut⟩)⟩

theorem inspected (cert : WorkerRecipe.Certificate l o root v u order) (site : WorkerRecipe.Needed l o root n)
    (context : Context l r) (inputs : Inputs l r u) (op : Optimization l r o root u) :
    WorkerRecipe.part l o root n = WorkerRecipe.part r o root n := by
  have read : n ∈ u.bodies ∨ n ∈ u.boundaries := (needed cert site).elim (fun h => .inr h.2) (fun h => .inl h.2)
  have copies := op.copies n read
  rw [shape,shape,←copies]
  rcases needed cert site with ⟨cut,mem⟩|⟨open_,mem⟩
  · rw [←inputs.shared n (.inr mem)]
    simp only [cut_iff,cut,↓reduceIte]
    have ⟨body,effects⟩ := Prod.mk.inj (inputs.contacts n mem)
    have atRoot := present (l:=l) (o:=o) (root:=root) (n:=root) (fun c => c.1 rfl)
    have origin := declaration (inputs.bodies root ((cert.reads _).mpr (.inr ⟨root,.root,atRoot⟩)))
    have types := inputs.types context read
    have cold := (Prod.mk.inj (Prod.mk.inj types).2).1
    unfold hidden watch RecipeOptions.external
    rw [body,effects,(inputs.arguments context read).1,cold,sameImport types,origin]
    cases opt : o.optimize
    · rfl
    · rw [op.localMode opt]
  · have boundary := inputs.shared n (.inl mem)
    rw [←boundary]
    simp only [cut_iff,open_,↓reduceIte]
    have ⟨body,calls⟩ := op.opened inputs mem
    have formals := declaration (inputs.bodies n mem)
    have name : (Contents.localBody l o root n).decl.name ∈ keys l u := by
      rw [(BodyGrants.localBody _ _ _ _).name]; exact keys_body mem
    unfold localRow
    simp only [inputs.callees context body name,formals,body,calls,boundary]

end ViveProofs.Packages.Receipts
