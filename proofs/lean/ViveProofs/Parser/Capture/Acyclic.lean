-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Dependencies

/-! The graph's ordinary import relation is well founded on physical
    file paths, including aliases that share one target. Its edges are
    defined by the actual imports and the recorded file mapping. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (ModuleCapture UnitSource ImportDecl ModuleGraph)
open Vive.Surface.ModuleGraph.Traversal (ReadState Step initial child importLabel)
open Std (HashSet)

def AtLabel (c : ModuleCapture) (p : String → Prop) (label : String) :=
  ∀ path, (labels c)[label]? = some path → p path

private theorem at_label (hit : (labels c)[label]? = some path) (ok : p path) : AtLabel c p label :=
  fun _ other => (Option.some.inj (hit.symm.trans other)) ▸ ok

def OnImports (c : ModuleCapture) (p : String → Prop) (deps : List ImportDecl) :=
  ∀ dep ∈ deps, AtLabel c p (importLabel dep)

/-- The induction step may use the predicate at each imported file. -/
def InductiveStep (c : ModuleCapture) (p : String → Prop) (units : Array UnitSource) (frames : Frames) :=
  ∀ u ∈ units, OnImports c p (imported frames u).toList → p u.path

private theorem Extends.build (h : Extends s t) (derive : InductiveStep c p t.units t.frames) :
    InductiveStep c p s.units s.frames := by
  intro u member ready
  apply derive u (h.units u member)
  rwa [h.imports member]

private def Obligations (c : ModuleCapture) (p : String → Prop) : List Step → Prop
  | [] => True
  | .openFile label .. :: jobs => AtLabel c p label → Obligations c p jobs
  | .closeFile path :: jobs => p path ∧ Obligations c p jobs

private theorem schedule (given : OnImports c p deps → Obligations c p jobs) :
    Obligations c p (deps.map (child label) ++ jobs) := by
  induction deps with
  | nil => exact given (by simp [OnImports])
  | cons d ds ih =>
    intro first
    exact ih (fun others => given (List.forall_mem_cons.mpr ⟨first,others⟩))

private def Done (s : ReadState) (p : String → Prop) :=
  ∀ u ∈ s.units, ¬s.active.contains u.path → p u.path

private theorem Done.publish (old : Done s p) : Done (s.publish u frame original jobs) p := by
  intro v member ready
  simp [ReadState.publish,HashSet.contains_insert] at ready
  rcases Array.mem_push.mp member with known | rfl
  · exact old v known (Bool.eq_false_iff.mp ready.2)
  · exact (ready.1 rfl).elim

private theorem Done.complete (old : Done s p) (here : p path) : Done (s.complete path jobs) p := by
  intro u member ready
  by_cases eq : path = u.path
  · rwa [eq] at here
  · exact old u member (by simpa [ReadState.complete,HashSet.contains_erase,eq] using ready)

private theorem Reachable.order (reach : Reachable c docs s) (build : InductiveStep c p s.units s.frames) :
    Done s p ∧ Obligations c p s.pending := by
  induction reach with
  | root => simp [Done,initial,Obligations]
  | after before move ih =>
    have idx := before.index
    obtain ⟨done,jobs⟩ := ih ((move.preserves idx).build build)
    cases move with
    | close at_ =>
      rw [at_] at jobs
      exact ⟨done.complete jobs.1,jobs.2⟩
    | share at_ resolved inactive old =>
      rw [at_] at jobs
      obtain ⟨unit,same⟩ := idx.source old
      have target := done _ unit (same ▸ inactive)
      exact ⟨done,jobs (at_label resolved (same ▸ target))⟩
    | @open_ rest label fromFile site expected path text _ at_ resolved _ _ _ load =>
      cases load with
      | @parsed tree frame _ _ fresh =>
        rw [at_] at jobs
        let unit := (⟨path,label,text,tree⟩ : UnitSource)
        have applyUnit := build unit (Array.mem_push.mpr (.inr rfl))
        unfold imported at applyUnit
        rw [idx.track.created (u := unit) fresh] at applyUnit
        refine ⟨Done.publish (s := _) done,schedule ?_⟩
        intro inputs
        have result := applyUnit inputs
        exact ⟨result,jobs (at_label resolved result)⟩

theorem Reachable.induct (reach : Reachable c docs s) (finish : s.pending = [])
    (build : InductiveStep c p s.units s.frames) (mem : u ∈ s.units) : p u.path :=
  (reach.order build).1 u mem (reach.inactive finish)

/-- Path `dep` is required by the importing file `file`. -/
def Dependency (g : ModuleGraph) (dep file : String) :=
  ∃ u ∈ g.modules, u.path = file ∧ ∃ d ∈ imported g.frames u, (importLabel d,dep) ∈ g.logicalFiles

theorem Reachable.accessible (h : Reachable c docs s) (finish : s.pending = []) (unit : u ∈ s.units) :
    Acc (Dependency s.graph) u.path := by
  apply h.induct finish (p := Acc (Dependency s.graph)) _ unit
  intro v mem req
  constructor
  rintro p ⟨w,member,same,d,dep,ref⟩
  have eq := h.index.samePath member mem same
  subst w
  exact req d (Array.mem_toList.mpr dep) p (h.links.1 _ ref).1

theorem Reachable.wellFounded (h : Reachable c docs s) (finish : s.pending = []) : WellFounded (Dependency s.graph) := by
  constructor
  intro path
  by_cases present : ∃ u ∈ s.units, u.path = path
  · obtain ⟨u,member,rfl⟩ := present
    exact h.accessible finish member
  · constructor
    rintro _ ⟨u,mem,same,_⟩
    exact (present ⟨u,mem,same⟩).elim

def Target (g : ModuleGraph) (d : ImportDecl) (v : UnitSource) :=
  v ∈ g.modules ∧ (importLabel d,v.path) ∈ g.logicalFiles ∧ v.parsed.name.text = d.path.text

def Resolved (g : ModuleGraph) :=
  ∀ u ∈ g.modules, Unique (imported g.frames u) ∧ ∀ d ∈ imported g.frames u, ∃ v, Target g d v

theorem Reachable.targets (h : Reachable c docs s) (finish : s.pending = []) : Resolved s.graph := by
  intro u mem
  obtain ⟨unique_,imports⟩ := h.resolved finish mem
  refine ⟨unique_,fun d dep => ?_⟩
  have answer := imports _ (List.mem_map.mpr ⟨d,Array.mem_toList.mpr dep,rfl⟩)
  obtain ⟨v,unit,link,same⟩ := answer
  exact ⟨v,unit,link,(same _ rfl).symm⟩

end ViveProofs.Parser.Capture
