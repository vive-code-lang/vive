-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Snapshot.Mapping

/-! A successful recursive import visit adds its root, preserves earlier files and selects each supplied buffer over disk. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Capture
open Vive.Source
open Returned

open Lean.Order
open scoped Vive.Analysis.IOOrder
open _root_.System (FilePath)

/-- Reusing the projected header for the provider catalog yields the
    same admission as independently requesting the catalog and frame. -/
theorem admit_frame (files : Files) (g : Vive.Surface.ModuleGraph) :
    files.admitFrame g = (files.valueCatalog g >>= fun provider => frameGraph g provider) := rfl

def FromGraph (g : Vive.Surface.ModuleGraph) (f : Vive.Surface.Frontend) :=
  ∃ provider file frame, frameGraph g provider = .ok (file,frame,some f)

/-- Only the first visit may supply value contracts. When the caller
    supplied a graph, those contracts come from admitting that graph. -/
def Entry (s : Snapshot) (v : Option Vive.Surface.Frontend) :=
  v = s.entryValues? ∨ s.texts.isEmpty ∧
    ∀ g f, s.entryGraph? = some g → v = some f → FromGraph g f

theorem Entry.kept (h : Entry s v) (present : has s.texts key) : v = s.entryValues? := by
  rcases h with same | ⟨empty,_⟩
  · exact same
  simp [has,List.isEmpty_iff.mp empty] at present

structure After (tab : Table) (prior : Snapshot) (key : String) (out : Snapshot) : Prop where
  valid : Recorded tab out
  extends_ : Extends prior out
  present : has out.texts key
  entry : Entry prior out.entryValues?

theorem After.added (valid : Recorded tab prior) (missing : ¬prior.seen.contains key) (value : Reading tab key text)
    (parsed : Update (add prior key text) next) (same : next.entryValues? = prior.entryValues?) :
    After tab prior key next := by
  refine ⟨(valid.new missing value).copy parsed.1,(Extends.add ..).trans parsed.2,?_,.inl same⟩
  rw [parsed.1.2]
  exact List.mem_cons_self

theorem After.descend (parent : After tab prior name state) (same : Update state t)
    (child : After tab t dep final_) (entry : t.entryValues? = state.entryValues?) : After tab prior name final_ := by
  have kept := same.2.trans child.extends_
  have values := child.entry.kept (same.2.keep parent.present)
  exact ⟨child.valid,parent.extends_.trans kept,kept.keep parent.present,by rw [values,entry]; exact parent.entry⟩

def Law (tab : Table) (key : String) (s : Snapshot) (action : IO Snapshot) :=
  ∀ initial out finish, Returned action initial out finish → Recorded tab s → After tab s key out

private theorem admissible_law (tab : Table) (key : String) (s : Snapshot) : admissible (Law tab key s) :=
  Vive.Analysis.IOOrder.success (fun _ z _ => Recorded tab s → After tab s key z)

abbrev Walker := FilePath → Snapshot → ImportContext → IO Snapshot

private def Safe (tab : Table) (f : Walker) := ∀ key s site, Law tab key.toString s (f key s site)

private theorem admissible_safe (tab : Table) : admissible (Safe tab) := by
  unfold Safe
  apply admissible_pi_apply (fun (key : FilePath) (g : Snapshot → ImportContext → IO Snapshot) => ∀ s site, Law tab key.toString s (g s site))
  intro key
  apply admissible_pi_apply (fun (s : Snapshot) (g : ImportContext → IO Snapshot) => ∀ site, Law tab key.toString s (g site))
  intro s
  exact admissible_pi_apply (fun _ => Law tab key.toString s) (fun _ => admissible_law tab key.toString s)

private theorem Update.retain {x y : Snapshot} (h : Update x y) (values) :
    Update x {y with frontends? := values} :=
  ⟨h.1,h.2.added,h.2.prepared,h.2.module_⟩

private theorem visits (tab : Table) (choices : Implementations) : Safe tab (fun k s site => Snapshot.collect k s tab choices site) := by
  apply Snapshot.collect.fixpoint_induct tab choices (Safe tab) (admissible_safe tab)
  intro go ih path prior site u z v run valid
  simp only [proceed] at run
  split at run
  · rename_i already
    cases (given.mp run).1
    exact ⟨valid.copy ⟨rfl,rfl⟩,.unchanged rfl rfl (fun _ => rfl),(valid.index _).mp already,.inl rfl⟩
  rename_i missing
  obtain ⟨text,_,fetch,run⟩ := then_.mp run
  obtain ⟨⟨initial,⟨imports,values,scope⟩⟩,_,parse,run⟩ := then_.mp run
  obtain ⟨updated,unchanged,selection⟩ := parsed parse List.mem_cons_self
  have base : After tab prior path.toString initial := .added valid missing ⟨_,_,_,fetch⟩ updated unchanged
  obtain ⟨out,_,steps,run⟩ := then_.mp run
  have deps : After tab initial path.toString out := by
    rw [←Array.forIn_toList] at steps
    refine loop steps (After tab initial path.toString)
      ⟨base.valid.copy ⟨rfl,rfl⟩,.unchanged rfl rfl (fun _ => rfl),base.present,.inl rfl⟩ ?_
    intro dep state a move b prev step
    obtain ⟨selector,_,_,step⟩ := then_.mp step
    obtain ⟨⟨parent,child⟩,_,sel,step⟩ := then_.mp step
    obtain ⟨next,_,call,done⟩ := then_.mp step
    cases (given.mp done).1
    obtain ⟨same,entry,_⟩ := resolved sel
    exact prev.descend (same.edge _) (ih _ _ _ _ _ _ call (prev.valid.copy same.1)) entry
  have moved := base.extends_.trans deps.extends_
  have kept : Entry prior out.entryValues? := .inl ((deps.entry.kept base.present).trans unchanged)
  cases values with
  | none =>
    cases (given.mp run).1
    exact ⟨deps.valid,moved,deps.present,kept⟩
  | some graph =>
    obtain ⟨_,more⟩ := deps.extends_.added
    have mem : (path.toString,text) ∈ out.texts := by
      rw [more,updated.1.2]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨preamble,seed⟩ := selection graph rfl
    have final_ : Update out z ∧ Entry prior z.entryValues? := by
      simp only [proceed] at run
      split at run
      · obtain ⟨⟨m,front⟩,_,_,done⟩ := then_.mp run
        cases (given.mp done).1
        exact ⟨(Update.linked ⟨text,mem,preamble⟩ m).retain _,kept⟩
      · obtain ⟨⟨_,m,front⟩,loaded,done⟩ := Returned.before.mp run
        cases (given.mp done).1
        refine ⟨(Update.framed ⟨text,mem,preamble⟩ m _).retain _,?_⟩
        change Entry prior (if prior.texts.isEmpty then front else out.entryValues?)
        split
        · rename_i first
          right
          refine ⟨first,?_⟩
          intro g f choice hit
          change prior.entryGraph? = none ∨ prior.entryGraph? = some graph at seed
          rw [choice] at seed
          rcases seed with bad | eq
          · cases bad
          cases Option.some.inj eq
          rw [admit_frame] at loaded
          obtain ⟨provider,_,read⟩ := Result.bind_ok loaded
          exact ⟨provider,_,_,by simpa [hit] using read⟩
        · exact kept
    exact ⟨deps.valid.copy final_.1.1,moved.trans final_.1.2,final_.1.1.2.symm ▸ deps.present,final_.2⟩

theorem visit (run : Returned (Snapshot.visit path s tab choices site) u z v) (before : Recorded tab s) :
    After tab s path.toString z := by
  unfold Snapshot.visit at run
  obtain ⟨_,_,collected,run⟩ := then_.mp run
  obtain ⟨_,_,_,done⟩ := then_.mp run
  cases (given.mp done).1
  exact visits tab choices path s site _ _ _ collected before

theorem requested_text (run : Returned (Snapshot.visit path s tab choices site) u z v) (before : Recorded tab s)
    (supply : tab[path.toString]? = some source) : (path.toString,source) ∈ z.texts := by
  have after_ := visit run before
  obtain ⟨text,mem⟩ := has_iff.mp after_.present
  have same := after_.valid.text _ mem _ supply
  exact same ▸ mem

end Capture

end ViveProofs.Diagnostics.Editor
