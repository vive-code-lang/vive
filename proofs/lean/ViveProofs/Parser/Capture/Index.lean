-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Closure

/-! Each path index points to exactly its published source unit.
    Module names and physical paths are independently unique. A
    companion entry always belongs to a published module. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (UnitSource)
open Vive.Surface.ModuleGraph.Traversal (ReadState initial Step)
open Std (HashMap HashSet)

def Access (units : Array UnitSource) (path : String) (i : Nat) :=
  ∃ u, units[i]? = some u ∧ u.path = path

def paths (units : Array UnitSource) := units.toList.map (·.path)
def names (units : Array UnitSource) := units.toList.map (·.parsed.name.text)

structure Index (s : ReadState) : Prop where
  lookup : ∀ path i, s.byPath[path]? = some i ↔ Access s.units path i
  named : ∀ n, s.byName.contains n ↔ n ∈ names s.units
  pathsUnique : (paths s.units).Nodup
  namesUnique : (names s.units).Nodup
  companion : ∀ n, s.frames.contains n → s.byName.contains n

theorem Index.source {i : Nat} (idx : Index s) (hit : s.byPath[path]? = some i) :
    s.units[i]! ∈ s.units ∧ s.units[i]!.path = path := by
  obtain ⟨u,at_,name⟩ := (idx.lookup _ _).mp hit
  obtain ⟨live,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
  rw [getElem!_pos s.units i live]
  exact ⟨Array.getElem_mem live,name⟩

theorem Index.contains (idx : Index s) (mem : u ∈ s.units) : s.byName.contains u.parsed.name.text :=
  (idx.named _).mpr (List.mem_map.mpr ⟨u,Array.mem_toList.mpr mem,rfl⟩)

theorem Index.unseen (idx : Index s) (miss : s.byPath[path]? = none) : path ∉ paths s.units := by
  intro mem
  obtain ⟨u,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp inside
  rw [(idx.lookup _ i).mpr ⟨u,by simpa using at_,rfl⟩] at miss
  cases miss

theorem Index.noFrame (idx : Index s) (fresh : ¬s.byName.contains n) : s.frames[n]? = none := by
  cases hit : s.frames[n]? with
  | none => rfl
  | some v =>
    apply False.elim
    apply fresh
    apply idx.companion
    simp [HashMap.contains_eq_isSome_getElem?,hit]

theorem Index.initial : Index (initial entry) := by
  constructor <;> simp [Vive.Surface.ModuleGraph.Traversal.initial,Access,paths,names]

theorem Index.track (idx : Index s) : Index (s.track label actual rest) :=
  ⟨idx.lookup,idx.named,idx.pathsUnique,idx.namesUnique,idx.companion⟩

theorem Index.complete (idx : Index s) : Index (s.complete path rest) :=
  ⟨idx.lookup,idx.named,idx.pathsUnique,idx.namesUnique,idx.companion⟩

private theorem access_push {units : Array UnitSource} : Access (units.push u) path i ↔
    (u.path = path ∧ i = units.size) ∨ Access units path i := by
  by_cases last : i = units.size <;> simp [Access,Array.getElem?_push,last]

private theorem append_unique (h : (xs : List String).Nodup) (fresh : v ∉ xs) : (xs ++ [v]).Nodup := by
  rw [List.Nodup,List.pairwise_append]
  refine ⟨h,by simp,?_⟩
  intro a ha b hb
  simp at hb
  subst b
  intro e; exact fresh (e ▸ ha)

theorem Index.publish (idx : Index s) (miss : s.byPath[u.path]? = none) (fresh : ¬s.byName.contains u.parsed.name.text) :
    Index (s.publish u frame original opens) := by
  constructor
  · intro path i
    change (s.byPath.insert u.path s.units.size)[path]? = some i ↔ Access (s.units.push u) path i
    rw [access_push,HashMap.getElem?_insert,←idx.lookup]
    by_cases eq : u.path = path
    · subst path; simp [miss,eq_comm]
    · simp [eq]
  · intro n
    change (s.byName.insert u.parsed.name.text).contains n ↔ n ∈ names (s.units.push u)
    rw [HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,idx.named]
    simp [names,or_comm,eq_comm]
  · simpa [ReadState.publish,paths] using append_unique idx.pathsUnique (idx.unseen miss)
  · simpa [ReadState.publish,names] using append_unique idx.namesUnique (fun m => fresh ((idx.named _).mpr m))
  · intro n mem
    cases frame <;> simp [ReadState.publish,HashSet.contains_insert,HashMap.contains_insert] at mem ⊢
    · exact .inr (idx.companion n mem)
    · exact mem.imp_right (idx.companion n)

theorem Reachable.index (h : Reachable c docs s) : Index s := by
  induction h with
  | root => exact .initial
  | after _ move ih =>
    cases move with
    | close => exact ih.complete
    | share => exact ih.track
    | open_ _ _ _ miss _ load =>
      cases load with
      | parsed _ _ fresh => exact ih.track.publish miss fresh

theorem Reachable.closing (h : Reachable c docs s) (active : s.active.contains file) :
    Step.closeFile file ∈ s.pending := by
  induction h with
  | root => simp [initial] at active
  | after prior move ih =>
    cases move with
    | close at_ =>
      simp [ReadState.complete,HashSet.contains_erase] at active
      have hit := ih active.2
      simpa [ReadState.complete,at_,Ne.symm active.1] using hit
    | share at_ =>
      have hit := ih active
      simpa [ReadState.track,at_] using hit
    | open_ at_ _ _ _ _ loaded =>
      cases loaded
      simp [ReadState.publish,ReadState.track,HashSet.contains_insert] at active
      rcases active with rfl | active
      · simp [ReadState.publish]
      · have hit := ih active
        rw [at_,List.mem_cons] at hit
        rcases hit with impossible | hit
        · cases impossible
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hit)

theorem Reachable.inactive (h : Reachable c docs s) (done : s.pending = []) : ¬s.active.contains file := by
  intro active
  have := h.closing active
  simp [done] at this

theorem Index.samePath (idx : Index s) (left : u ∈ s.units) (right : v ∈ s.units)
    (same : u.path = v.path) : u = v := by
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (Array.mem_toList.mpr left)
  obtain ⟨j,other⟩ := List.mem_iff_getElem?.mp (Array.mem_toList.mpr right)
  have l := (idx.lookup v.path i).mpr ⟨u,by simpa using hit,same⟩
  have r := (idx.lookup v.path j).mpr ⟨v,by simpa using other,rfl⟩
  cases Option.some.inj (l.symm.trans r)
  exact Option.some.inj (hit.symm.trans other)

end ViveProofs.Parser.Capture
