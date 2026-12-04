-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Prepare

/-! Complete and partial evaluations of the coordinates and replacement
    of one authored indexed store. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
open Core Reference
open Frame.Order (Phase Phases Visit Event Projected Segment)

variable {store : Store} {a : Assignment} {p : Frame.Order.Program} {q : CheckedProc}
  {initial slots : Slots} {policy : RunPolicy} {seen : Nat → Visit} {x y : Index}

def Index.expr (x : Index) := x.coordinate.expr

theorem Index.written {path : PlacePath} {coords : List Windows.Coordinate} {xs : List Index}
    (written : coords.map Windows.Coordinate.expr = path.coordinates)
    (inputs : xs.map Index.syntax = coords.zip path.selectors) :
    xs.map Index.expr = path.coordinates ∧ xs.map Index.fields = path.selectors := by
  have lengths : coords.length = path.selectors.length := by rw [path.lengths,←written,List.length_map]
  have indices : xs.map Index.coordinate = coords := by
    have h := congrArg (List.map Prod.fst) inputs
    rw [List.map_fst_zip (Nat.le_of_eq lengths),List.map_map] at h
    exact h
  constructor
  · rw [←written,←indices,List.map_map]; rfl
  · have h := congrArg (List.map Prod.snd) inputs
    rw [List.map_snd_zip (Nat.le_of_eq lengths.symm),List.map_map] at h
    exact h

theorem Prepared.syntax (ok : Prepared store p q a) :
    store.path.rebuild = requested store.target ∧ a.indices.map Index.expr = store.path.coordinates ∧
      a.indices.map Index.fields = store.path.selectors :=
  ⟨store.original.1,Index.written store.written ok.1⟩

def Index.at_ (seen : Nat → Visit) (i : Index) := readArg (seen i.value.ready).slots i.value.value

structure Staged (a : Assignment) (p : Frame.Order.Program) (q : CheckedProc) (policy : RunPolicy)
    (initial slots : Slots) (events : List Event) (seen : Nat → Visit) : Prop where
  sequence : a.phases.Samples p q policy initial slots events seen
  retained : ∀ x ∈ a.indices, x.value.Reads p q policy initial slots events seen

theorem Prepared.staged (ok : Prepared store p q a) (size : initial.size = q.decl.slots.length)
    (visit : Projected p q policy initial a.rhs.ready slots events) :
    ∃ seen, Staged a p q policy initial slots events seen := by
  obtain ⟨_,_,_,_,phases,each⟩ := ok
  obtain ⟨seen,points,sequence⟩ := phases.samples visit
  rw [size] at points
  exact ⟨seen,sequence,fun x h => (each x h).2.read size points⟩

theorem Staged.saved (timeline : Staged a p q policy initial slots log seen) (i : x ∈ a.indices) :
    readArg slots x.value.saved = x.at_ seen := (timeline.retained x i).2.2.2.2

private theorem Assignment.member (x : i ∈ a.indices) : i.phase ∈ a.phases.list :=
  List.mem_append_left _ (List.mem_map_of_mem x)

private theorem Assignment.last (a : Assignment) : a.rhs ∈ a.phases.list := by simp [phases]

theorem Staged.replacement (h : Staged a p q policy initial slots events seen) : seen a.rhs.ready = ⟨slots,events⟩ :=
  h.sequence.current (Phases.Marker.ready a.last)

theorem Staged.order (timeline : Staged a p q policy initial slots log seen) :
    a.indices.Pairwise (fun i j => (seen i.value.ready).events <+: (seen j.value.first).events) ∧
      (∀ i ∈ a.indices, (seen i.value.ready).events <+: (seen a.rhs.first).events) := by
  obtain ⟨order,_,rhs⟩ := List.pairwise_append.mp timeline.sequence.ordered.2.2
  constructor
  · exact List.Pairwise.imp_of_mem (fun {_ _} i j le => timeline.sequence.before _ _
      (Phases.Marker.ready (Assignment.member i)) (Phases.Marker.first (Assignment.member j)) le) (List.pairwise_map.mp order)
  · intro i mem
    exact timeline.sequence.before _ _ (Phases.Marker.ready (Assignment.member mem)) (Phases.Marker.first a.last)
      (rhs i.phase (List.mem_map_of_mem mem) a.rhs (.head _))

/-- Even during an interrupted assignment, the current suffix
    contains exactly the earlier coordinate and RHS boundaries. -/
theorem Prepared.prefix (ok : Prepared store p q a) (at_ : Projected p q policy initial pc slots log)
    (here : Frame.Order.Within a.phases.start a.rhs.ready pc) :
    ∃ trail, Segment p q policy initial a.phases.start pc slots log trail ∧
      ∀ phase ∈ a.indices.map Index.phase ++ [a.rhs], ∀ k ∈ [phase.first,phase.ready],
        (pc :: trail.map Prod.fst).count k = if k ≤ pc then 1 else 0 := by
  obtain ⟨trail,run,sites⟩ := ok.2.2.2.2.1.visited at_ here
  exact ⟨trail,run,fun x h k member => sites k ⟨x,h,by simpa using member⟩⟩

end Vive.Compiler.Correspondence.Framed.Indexed
