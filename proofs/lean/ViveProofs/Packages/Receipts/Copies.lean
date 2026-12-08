-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Receipts.Worker

/-! Explicit local copies use the materialized boundary's price and
    bank policy, independently of unrelated candidates. -/
namespace ViveProofs.Packages.Receipts
open Vive.Core Vive.Compiler.Package

section
open Std.DHashMap.Internal

private theorem raw {m : Raw₀ String (fun _ => _root_.Unit)} (h : Raw.WFImp m.1) (f : String → Bool) (n : String) :
    (m.filter fun k _ => f k).contains n ↔ m.contains n ∧ f n := by
  rw [Raw₀.contains_eq_containsKey (Raw₀.wfImp_filter h),Raw₀.contains_eq_containsKey h,
    Std.Internal.List.containsKey_of_perm Raw₀.toListModel_filter]
  simp only [Std.Internal.List.containsKey_eq_true_iff_exists_mem,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨p,⟨m,accepted⟩,rfl⟩; exact ⟨⟨p,m,rfl⟩,accepted⟩
  · rintro ⟨⟨p,m,rfl⟩,accepted⟩; exact ⟨p,⟨m,accepted⟩,rfl⟩

theorem filtered (t : Std.HashSet String) (f : String → Bool) (n : String) :
    (t.filter f).contains n ↔ t.contains n ∧ f n :=
  raw (m := ⟨t.inner.inner.1, t.inner.inner.2.size_buckets_pos⟩) (Raw.WF.out t.inner.inner.2) f n

end

variable {l r : Placement} {o : RecipeOptions} {u : UnitReads} {root n : String}

def Copyable (l : Placement) (n : String) :=
  n ∈ l.boundaries ∧ (l.prices.getD n none).isSome ∧ l.convention.banked n = false

theorem copyable (h : Layout.Derived l p es trusted sums obj pub closed selection) :
    l.localCopies.get.contains n ↔ Copyable l n := by
  rw [h.localCopies,filtered]
  simp [Copyable,Std.HashSet.mem_iff_contains]

theorem Optimization.explicit (left : Layout.Derived l p es trusted sums obj pub closed sel)
    (right : Layout.Derived r q es' trust' sums' obj' pub' closed' sel')
    (old : l.localImports root) (new : r.localImports root)
    (cost : ∀ n, n ∈ u.bodies ∨ n ∈ u.boundaries → (Copyable l n ↔ Copyable r n))
    (sources : ∀ n, n ∈ u.bodies ∨ n ∈ u.boundaries →
      o.external l.workers.byName[root]!.decl.origin l.workers.byName[n]! =
        o.external r.workers.byName[root]!.decl.origin r.workers.byName[n]!)
    (entry : o.separate.contains root →
      (l.facts.read root).body.decl.nativeLeaf = (r.facts.read root).body.decl.nativeLeaf)
    (frames : o.optimize → FrameInputs l r o root u)
    (calls : o.inlineCalls → ∀ n ∈ u.bodies, substituted l o root n = substituted r o root n) : Optimization l r o root u := by
  by_cases on : o.optimize
  · refine ⟨?_,frames,fun _ => old.trans new.symm,fun n hit => ?_,?_,calls⟩
    · have hosts {x : Placement} (h : x.localImports root) : x.convention.hostOnly :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
      intro _
      funext contacts
      unfold Placement.sourceLinks
      rw [hosts old,hosts new]
      by_cases named : o.separate.contains root
      · rw [entry named]
      · simp [named]
    · simp only [WorkerRecipe.copies,Placement.copies,old,new,on,Bool.true_and,↓reduceIte]
      have same := Bool.eq_iff_iff.mpr ((copyable left).trans ((cost n hit).trans (copyable right).symm))
      rw [same,sources n hit]
    · simp [WorkerRecipe.examined,Placement.copies,old,new,on]
  · exact Optimization.plain (by simpa using on)

open Vive.Analysis.Reachable

private def replaceBodies (f : Body → Body) (out : UnitContent) :=
  {out with bodies := out.bodies.map f}

private theorem replaceAdd (f : Body → Body) (out : UnitContent) (p : Part)
    (tables : {p with body := f p.body}.initializer? = p.initializer?) :
    (replaceBodies f out).add {p with body := f p.body} = replaceBodies f (out.add p) := by
  cases h : p.access <;> rw [h] at tables <;>
    simp only [replaceBodies,UnitContent.add,h,tables,Array.map_push]

private theorem replaceRows (f : Body → Body) (l r : String → Part) (names : List String) (start : UnitContent)
    (agree : ∀ n ∈ names, r n = {l n with body := f (l n).body} ∧ (r n).initializer? = (l n).initializer?) :
    (names.map r).foldl UnitContent.add (replaceBodies f start) =
      replaceBodies f ((names.map l).foldl UnitContent.add start) := by
  induction names generalizing start with
  | nil => rfl
  | cons n rest ih =>
    obtain ⟨step,table⟩ := agree n List.mem_cons_self
    rw [step] at table
    simp only [List.map_cons,List.foldl_cons,step,replaceAdd _ _ _ table]
    exact ih _ (fun k m => agree k (List.mem_cons_of_mem _ m))

/-- If the opened parts retain their edges, imports and initializer roles, a
    fresh traversal returns the same receipt and ordered, replaced bodies. -/
theorem replacedContents (f : Body → Body) (read : gatherParts left before seen member = .ok rows)
    (changes : ∀ n ∈ rows.members,
      right after member n = {left before member n with body := f (left before member n).body} ∧
        (right after member n).initializer? = (left before member n).initializer?) :
    ∃ out, gatherParts right after seen member = .ok out ∧
      (∀ n, out.members.contains n = rows.members.contains n) ∧
      out.value = {rows.value with bodies := rows.value.bodies.map f} := by
  obtain ⟨names,walk,members,items⟩ := foldFromRoots_order read
  have same n (hit : n ∈ names) := changes n (by simpa [Std.HashSet.mem_iff_contains,members] using hit)
  let edges := fun (part : Part) => (Except.ok part.targets : Result (List String))
  have next : reachableFromRoots [member] (edges ∘ right after member) = .ok names := by
    apply reachableFromRoots_transport walk
    intro n hit xs e
    simpa [edges,(same n hit).1] using e
  let start : UnitContent := {reads := seen.bodies}
  obtain ⟨out,run,mapped,done⟩ := foldFromRoots_of_order (add := UnitContent.add) (start := start) next
  refine ⟨out,run,fun n => (mapped n).trans (members n).symm,?_⟩
  rw [done,items]
  exact replaceRows f _ _ names start same

/-- Observations outside the ordered traversal. A changed definition keeps
    the records and external links required by this worker. -/
structure CopyInputs (l r : Placement) (o : RecipeOptions) (root : String)
    (v : Recipe) (u : UnitReads) (next : List Body) : Prop extends Policy l r root where
  decl : r.workers.byName[root]!.decl = l.workers.byName[root]!.decl
  shared : r.boundaries.contains root = l.boundaries.contains root
  localImports : r.localImports root = l.localImports root
  rootPart : WorkerRecipe.part r o root root = WorkerRecipe.part l o root root
  examined : WorkerRecipe.examined r o root = WorkerRecipe.examined l o root
  catalog : r.workers.graph.records = l.workers.graph.records
  layout : r.unitRecords (WorkerRecipe.types next) = .ok v.records
  states : WorkerRecipe.handles v.records next = WorkerRecipe.handles v.records v.bodies
  residents : r.workers.graph.residentEdits = l.workers.graph.residentEdits
  links : r.sourceLinks o.separate root u.boundaries = l.sourceLinks o.separate root u.boundaries
  literals : r.literalReads o u.boundaries root = l.literalReads o u.boundaries root
  images : r.rowImages next = l.rowImages v.bodies
  offers : r.frameUses next v.directCalls = l.frameUses v.bodies v.directCalls
  initializers : ∀ ts ns, l.initializerNames ts = .ok ns → l.initializers? ns = v.initializers? →
    r.initializerNames ts = .ok ns ∧ r.initializers? ns = v.initializers?

/-- Replacing a local copy reproduces the fresh recipe when the
    other observations of its caller agree. This includes the full read receipt. -/
theorem replacedWorker (f : Body → Body)
    (read : buildWorker l o root = .ok (v,u)) (same : CopyInputs l r o root v u (v.bodies.map f))
    (change : ∀ n, WorkerRecipe.Needed l o root n →
      let old := WorkerRecipe.part l o root n
      let fresh := WorkerRecipe.part r o root n
      fresh = {old with body := f old.body} ∧ fresh.initializer? = old.initializer?) :
    buildWorker r o root = .ok ({v with bodies := v.bodies.map f},u) := by
  obtain ⟨rows,hit,done⟩ := Result.bind_ok read
  obtain ⟨records,types,then_⟩ := Result.bind_ok done
  obtain ⟨names,scan,assigned⟩ := Result.bind_ok then_
  obtain ⟨_,_,paths,_⟩ := Contents.gathered hit
  obtain ⟨out,next,seen,updated⟩ := replacedContents f hit fun n h => change n ((paths n).mp h)
  have examined := same.examined
  unfold WorkerRecipe.examined at examined
  change r.gather o (r.copies o.optimize root).1 (l.copies o.optimize root).2 root = .ok out at next
  change l.initializerNames rows.value.tables = .ok names at scan
  have written := Except.ok.inj assigned
  have ini : l.initializers? names = v.initializers? := congrArg (fun x => x.1.initializers?) written
  obtain ⟨roots,defs⟩ := same.initializers _ names scan ini
  have part := same.rootPart
  unfold WorkerRecipe.part WorkerRecipe.copies at part
  have members : out.members.contains = rows.members.contains := funext seen
  have choose := same.layout
  unfold WorkerRecipe.types at choose
  have hs := same.states
  unfold WorkerRecipe.handles at hs
  cases assigned
  unfold buildWorker workerFrom
  dsimp only
  simp only [examined,next,bind,Except.bind,updated,Array.toList_map,choose,roots,defs,members,hs,
    same.links,same.literals,same.images,same.offers,same.residents,same.catalog,same.decl,same.localImports,
    same.shared,part,←same.frames,←same.flags,←same.runtime,←same.fresh]
  rfl

/-- A host entry that owns its worker inherits replacement of the worker bodies. -/
theorem replacedHost {e : Export} (f : Body → Body)
    (entry : l.workers.exportRoot e = root) (binding : r.workers.exportRoot e = root)
    (owns : l.hostDefinition e) (read : buildHost l o e = .ok (v,u))
    (old : buildWorker l o root = .ok (w,u))
    (updated : buildWorker r o root = .ok ({w with bodies := w.bodies.map f},u))
    (same : CopyInputs l r o root w u (w.bodies.map f)) :
    buildHost r o e = .ok ({v with bodies := v.bodies.map f},u) := by
  have next : r.hostDefinition e := by
    simpa [Placement.hostDefinition,entry,binding,same.shared,same.decl] using owns
  unfold buildHost hostFrom at read ⊢
  simp only [owns,next,entry,binding,old,updated,Bool.not_true, Bool.false_eq_true,↓reduceIte,
    bind, Except.bind, pure, Except.pure] at read ⊢
  cases read
  rw [same.decl, ←same.runtime]

end ViveProofs.Packages.Receipts
