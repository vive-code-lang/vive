-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Acyclic

/-! No extraneous source units occur in a reconstructed graph. An
    open is either the requested entry or a child of an earlier unit.
    Publishing the file extends a path of imports from the entry. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (ModuleCapture ModuleGraph UnitSource)
open Vive.Surface.ModuleGraph.Traversal (ReadState Step initial importLabel)
open Relation (TransGen)

private def Source (c : ModuleCapture) (s : ReadState) : Step → Prop
  | .openFile label .. => label = c.entry ∨ ∃ u ∈ s.units, ∃ d ∈ imported s.frames u, importLabel d = label
  | .closeFile _ => True

private theorem Extends.source (h : Extends s t) (known : Source c s job) : Source c t job := by
  cases job with
  | closeFile => trivial
  | openFile =>
    rcases known with root | ⟨u,mem,d,dep,name⟩
    · exact .inl root
    · exact .inr ⟨u,h.units _ mem,d,by rwa [h.imports mem],name⟩

private theorem Reachable.sources (h : Reachable c docs s) : ∀ job ∈ s.pending, Source c s job := by
  induction h with
  | root => simp [initial,Source]
  | after prior move ih =>
    have keep := move.preserves prior.index
    intro job mem
    cases move with
    | close at_ | share at_ =>
      rw [at_] at ih
      exact keep.source (ih job (List.mem_cons_of_mem _ mem))
    | @open_ rest label fromFile site expected path text _ at_ _ _ _ _ load =>
      cases load with
      | @parsed tree frame _ _ fresh =>
        rcases List.mem_append.mp mem with new | tail
        · obtain ⟨d,dep,rfl⟩ := List.mem_map.mp new
          let u := (⟨path,label,text,tree⟩ : UnitSource)
          refine .inr ⟨u,Array.mem_push.mpr (.inr rfl),d,?_,rfl⟩
          unfold imported
          rw [prior.index.track.created (u := u) fresh]
          exact Array.mem_toList.mp dep
        · rcases List.mem_cons.mp tail with rfl | old
          · trivial
          · rw [at_] at ih
            exact keep.source (ih job (List.mem_cons_of_mem _ old))

theorem Extends.dependency (h : Extends s t) (edge : Dependency s.graph a b) : Dependency t.graph a b := by
  obtain ⟨u,mem,file,d,dep,alias⟩ := edge
  refine ⟨u,h.units _ mem,file,d,?_,h.files _ alias⟩
  change d ∈ imported t.frames u
  rwa [h.imports mem]

def Descendant (g : ModuleGraph) (file root : String) := file = root ∨ TransGen (Dependency g) file root

theorem Descendant.extend (h : Descendant g mid root) (edge : Dependency g file mid) : Descendant g file root :=
  .inr (h.elim (fun eq => eq ▸ .single edge) (fun tail => TransGen.trans (.single edge) tail))

theorem Extends.descendant (h : Extends s t) (known : Descendant s.graph file root) : Descendant t.graph file root := by
  rcases known with eq | proof
  · exact .inl eq
  · right
    induction proof with
    | single x => exact .single (h.dependency x)
    | tail _ x ih => exact .tail ih (h.dependency x)

private def FromEntry (c : ModuleCapture) (s : ReadState) (u : UnitSource) :=
  ∃ path, (labels c)[c.entry]? = some path ∧ Descendant s.graph u.path path

private theorem Extends.fromEntry (h : Extends s t) (old : FromEntry c s u) : FromEntry c t u := by
  obtain ⟨path,key,trail⟩ := old
  exact ⟨path,key,h.descendant trail⟩

private theorem Reachable.fromEntry (h : Reachable c docs s) : ∀ u ∈ s.units, FromEntry c s u := by
  induction h with
  | root => simp [initial]
  | after prior move ih =>
    have keep := move.preserves prior.index
    intro u mem
    cases move with
    | close | share => exact keep.fromEntry (ih u mem)
    | open_ at_ resolved _ _ _ load =>
      cases load
      rcases Array.mem_push.mp mem with old | rfl
      · exact keep.fromEntry (ih u old)
      · have pending := prior.sources
        rw [at_] at pending
        rcases pending _ List.mem_cons_self with eq | ⟨v,mem,d,dep,file⟩
        · exact ⟨_,eq ▸ resolved,.inl rfl⟩
        · obtain ⟨path,key,trail⟩ := keep.fromEntry (ih v mem)
          refine ⟨path,key,trail.extend ⟨v,keep.units _ mem,rfl,d,?_,?_⟩⟩
          · simp only [ReadState.graph]
            rwa [keep.imports mem]
          · rw [file]
            exact Array.mem_push.mpr (.inr rfl)

def Connected (g : ModuleGraph) := ∀ u ∈ g.modules, Descendant g u.path g.modules[0]!.path

theorem Reachable.connected (h : Reachable c docs s) (finish : s.pending = []) : Connected s.graph := by
  intro u member
  obtain ⟨e,root,lab,_⟩ := h.rootUnit finish
  obtain ⟨path,key,trail⟩ := h.fromEntry u member
  have entry := (h.supplied _ (Array.mem_of_getElem? root)).1
  rw [lab,key] at entry
  cases entry
  obtain ⟨live,rfl⟩ := Array.getElem?_eq_some_iff.mp root
  simpa [ReadState.graph,getElem!_pos s.units 0 live] using trail

end ViveProofs.Parser.Capture
