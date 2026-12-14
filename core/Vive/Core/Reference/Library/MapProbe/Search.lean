-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Cycle

/-! A probe through a sparse table agrees with a full scan whenever
    matching entries are unique and reachable from the query's home.
    The predicate compares keys independently of the cached digests. -/
namespace Vive.Core.Reference.Library.MapProbe
open Cycle

structure Search (α : Type) where
  cells : Array (Option α)
  origin : Nat
  accepts : α → Bool

namespace Search
variable {α : Type} {s : Search α}

def width (s : Search α) := s.cells.size
def at? (s : Search α) (i : Nat) := s.cells[i]?.join
def entries (s : Search α) := s.cells.toList.filterMap id
def get (s : Search α) := s.entries.find? s.accepts
def pos (s : Search α) (d : Nat) := after s.width s.origin d
def dist (s : Search α) (i : Nat) := distance s.width s.origin i
private def stop (s : Search α) (d : Nat) :=
  match s.at? (s.pos d) with | some x => s.accepts x | none => true
def depth (s : Search α) := (List.range s.width).findIdx s.stop
def cursor (s : Search α) := s.pos s.depth

structure Valid (s : Search α) : Prop where
  home : 0<s.width → s.origin<s.width
  spare : s.width ≠ 0 → s.entries.length<s.width
  unique : ∀ i j x y, s.at? i=some x → s.at? j=some y → s.accepts x → s.accepts y → i=j
  reachable : ∀ i x, s.at? i=some x → s.accepts x → ∀ j<s.width, s.dist j<s.dist i → s.at? j≠none

theorem member (s : Search α) (x : α) : x ∈ s.entries ↔ ∃ i, s.at? i = some x := by
  rw [entries,List.mem_filterMap]
  simp only [id_eq,exists_eq_right,List.mem_iff_getElem?,Array.getElem?_toList,at?,Option.join_eq_some]

theorem inside (hit : s.at? i = some x) : i < s.width :=
  (Array.getElem?_eq_some_iff.mp (Option.join_eq_some.mp hit)).choose

private theorem hole (l : List (Option α)) (h : (l.filterMap id).length < l.length) : none ∈ l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases x with
    | none => exact .head xs
    | some y => exact .tail _ (ih (by simpa using h))

theorem vacancy (s : Search α) (lt : s.entries.length<s.width) : ∃ i<s.width, s.at? i=none := by
  have h := hole s.cells.toList (by simpa [width,entries] using lt)
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp h
  rw [Array.getElem?_toList] at e
  exact ⟨i,(Array.getElem?_eq_some_iff.mp e).choose,by rw [at?,e]; rfl⟩

theorem depth_le (s : Search α) : s.depth≤s.width := by
  simpa [depth] using List.findIdx_le_length (xs:=List.range s.width) (p:=s.stop)

theorem before (lt : d < s.depth) : ∃ x, s.at? (s.pos d)=some x ∧ s.accepts x=false := by
  have h := List.not_of_lt_findIdx (xs:=List.range s.width) (p:=s.stop) lt
  have miss : s.stop d = false := by simpa using h
  cases e : s.at? (s.pos d) with
  | none => simp [stop,e] at miss
  | some x => exact ⟨x,rfl,by simpa [stop,e] using miss⟩

theorem Valid.start (v : s.Valid) : s.pos 0=s.origin := by
  by_cases nz : s.width=0
  · simp [pos,nz,after]
  · simp [pos,after,v.home (by omega)]

theorem Valid.depth_lt (v : s.Valid) (nz : s.width ≠ 0) : s.depth<s.width := by
  obtain ⟨j,lt,h⟩ := s.vacancy (v.spare nz)
  have home := v.home (by omega)
  have near : s.dist j < s.width := distance_lt home lt
  by_cases past : s.dist j < s.depth
  · obtain ⟨_,e,_⟩ := before past
    rw [show s.pos (s.dist j)=j from after_distance home lt,h] at e
    contradiction
  · omega

theorem Valid.advance (v : s.Valid) (lt : d<s.depth) : next s.width (s.pos d)=s.pos (d+1) := by
  have top := s.depth_le
  have bound := v.depth_lt (by omega)
  exact after_succ (v.home (by omega)) (by omega)

theorem Valid.cursor_lt (v : s.Valid) (nz : s.width≠0) : s.cursor<s.width :=
  after_lt (v.home (by omega)) (v.depth_lt nz)

theorem Valid.cursor_fit (v : s.Valid) (origin : s.origin<n) (width : s.width<n) : s.cursor<n := by
  by_cases nz : s.width=0
  · rw [cursor,show s.depth=0 by have := s.depth_le;omega,v.start];exact origin
  · exact Nat.lt_trans (v.cursor_lt nz) width

theorem Valid.accepts (v : s.Valid) (e : s.at? s.cursor=some x) : s.accepts x := by
  have i := inside e
  have lt : (List.range s.width).findIdx s.stop < (List.range s.width).length := by
    simpa [depth] using v.depth_lt (by omega)
  have h := List.findIdx_getElem (w := lt)
  have out : s.stop s.depth=true := by simpa [depth] using h
  unfold stop at out
  rw [←cursor,e] at out
  exact out

theorem Valid.absent (v : s.Valid) (empty : s.at? s.cursor=none) : s.get=none := by
  rw [get,List.find?_eq_none]
  intro x mem yes
  obtain ⟨j,e⟩ := (s.member x).1 mem
  have lt := inside e
  have home := v.home (by omega)
  have nz : s.width≠0 := by omega
  have near := v.depth_lt nz
  have dist_ : s.dist s.cursor = s.depth := distance_after home near
  have back : s.pos (s.dist j) = j := after_distance home lt
  by_cases prior : s.dist j < s.depth
  · obtain ⟨y,hit,miss⟩ := before prior
    rw [back,e] at hit
    cases hit
    simp [miss] at yes
  by_cases same : s.dist j = s.depth
  · rw [cursor,←same,back,e] at empty
    contradiction
  · exact v.reachable j x e yes s.cursor (v.cursor_lt nz) (by omega) empty

theorem Valid.terminal (v : s.Valid) : s.at? s.cursor = s.get := by
  cases e : s.at? s.cursor with
  | none => exact (v.absent e).symm
  | some x =>
    have yes := v.accepts e
    cases h : s.get with
    | none => exact (List.find?_eq_none.mp h x ((s.member x).2 ⟨_,e⟩) yes).elim
    | some y =>
      obtain ⟨i,w⟩ := (s.member y).1 (List.mem_of_find?_eq_some h)
      rw [v.unique i _ y x w e (List.find?_some h) yes] at w
      exact e.symm.trans w
/-- Identical placement and agreement on the occupied buckets give
    the same probe cursor, even when the key predicates differ. -/
theorem cursor_eq {u : Search α} (cells : s.cells=u.cells) (origin : s.origin=u.origin)
    (accept : ∀ x∈s.entries, s.accepts x=u.accepts x) : s.cursor=u.cursor := by
  have size : s.width=u.width := congrArg Array.size cells
  have positions : s.pos=u.pos := by funext d;rw [pos,pos,size,origin]
  have tests : s.stop=u.stop := by
    funext d
    have equal : s.at? (s.pos d)=u.at? (u.pos d) := by rw [at?,at?,cells,positions]
    unfold stop
    rw [←equal]
    cases h : s.at? (s.pos d) with
    | none => rfl
    | some x => exact accept x ((s.member x).mpr ⟨_,h⟩)
  rw [cursor,cursor,depth,depth,size,tests,positions]

end Search
end Vive.Core.Reference.Library.MapProbe
