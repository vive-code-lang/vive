-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.Template.Retained

/-! Block placement can move a literal root but cannot erase it.
    This includes roots before the first splice, whose positions
    are assigned lazily when the splice first opens. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Parser.Family.Expansion (capturedRows)
open Parser.Family.Fragment (Tree leaves packed ordinals blocks pieces positions)
open Vive.Surface.Frame.FamilyFragment.Body (Blocks Piece align start close line Placement)
open Vive.Surface.Frame.FamilyBody (padding)
open Vive.Surface.Frame (ExpandedRow)

private def Present (i : Nat) (bs : Blocks) :=
  ∀ ps, bs = some ps → ∃ r note, Piece.line r i note ∈ ps.toList

private theorem Present.push (h : Present i (some ps)) (p : Piece) : Present i (some (ps.push p)) := by
  obtain ⟨r,n,mem⟩ := h _ rfl
  intro _ eq
  cases eq
  exact ⟨r,n,by simp [mem]⟩

private theorem started (seen : Array ExpandedRow) (live : i < seen.size) (h : Present i bs) :
    Present i (start bs mark seen) := by
  unfold start; split
  · intro _ eq
    cases eq
    refine ⟨seen[i],true,List.mem_of_getElem? (i:=i) ?_⟩
    simp [Array.getElem?_mapIdx,live]
  · exact h

private theorem carry (ts : List Tree) (seen : Array ExpandedRow) (live : i < seen.size) (h : Present i out) :
    Present i (pieces ts ignore notes j seen out) := by
  match ts with
  | [] => simpa [pieces] using h
  | .leaf r :: tail =>
    rw [pieces]
    apply carry tail _ (by simp; omega)
    cases out with
    | none => exact h
    | some ps => exact h.push _
  | .branch r u kids :: tail =>
    rw [pieces]
    apply carry tail _ (by simp; omega)
    have pre := started (mark:=Vive.Surface.Frame.FamilyFragment.Body.hole u) seen live h
    generalize start _ _ _ = before at pre ⊢
    cases before with
    | none => exact carry kids seen live pre
    | some bs =>
      generalize pieces _ _ _ _ _ _ = nested
      unfold close
      cases nested
      · simp [Present]
      · exact pre.push _
termination_by sizeOf ts

private theorem numbered (ts : List Tree) (seen : Array ExpandedRow) (k : Nat) (hit : ts[k]? = some (.leaf r)) :
    Present (seen.size+(leaves (ts.take k)).length) (pieces ts ignore notes j seen out) := by
  induction ts generalizing j seen out k with
  | nil => simp at hit
  | cons t tail ih =>
    cases k with
    | zero =>
      cases hit
      simp only [List.take_zero,leaves,List.length_nil,Nat.add_zero,pieces]
      apply carry tail _ (by simp)
      cases out with
      | none => simp [Present]
      | some ps =>
        intro _ eq
        cases eq
        let p := line r seen.size (ignore j) notes[j-1]?
        have hit : p ∈ (ps.push p).toList := by simp
        exact ⟨r,_,hit⟩
    | succ k =>
      cases t with
      | leaf l =>
        rw [pieces]
        simpa [leaves,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (seen.push l) k hit
      | branch s u kids =>
        rw [pieces]
        simpa [leaves,Nat.add_assoc] using ih (seen ++ (leaves kids).toArray) k hit

private theorem index_mem (hit : Piece.line r i note ∈ xs) : i ∈ ordinals xs := by
  induction xs with
  | nil => cases hit
  | cons piece tail ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · simp [ordinals]
    cases piece with
    | line => simp [ordinals,ih rest]
    | call _ _ post => rcases post with _ | ⟨width,body⟩ <;> simp [ordinals,ih rest]

private theorem root_mem {k : Nat} (hit : ts[k]? = some (.leaf r)) (hs : blocks prep ts = some tree) :
    (leaves (ts.take k)).length ∈ ordinals tree.toList := by
  unfold blocks at hs
  split at hs
  · obtain ⟨_,_,mem⟩ := numbered ts #[] k hit _ hs
    simpa using index_mem mem
  · cases hs

private theorem root_read {k : Nat} (hit : ts[k]? = some (.leaf r)) :
    (leaves ts)[(leaves (ts.take k)).length]? = some r := by
  have ⟨live,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have cut : leaves ts = leaves (ts.take k) ++ leaves (.leaf r :: ts.drop (k+1)) := by
    rw [←eq,←List.drop_eq_getElem_cons live,←Parser.Family.Fragment.leaves_append,List.take_append_drop]
  rw [cut,List.getElem?_append_right (by omega)]
  simp [leaves]

theorem Emitted.literal {k : Nat} (h : Emitted path deps prep trees out) (hit : trees[k]? = some (.leaf r)) :
    ∃ (ys : List ExpandedRow) (i width : Nat), capturedRows (some path) deps ys = out ∧ ys[i]? = some (align r width) ∧
      out.site? (i+1) = some (align r width).origin := by
  suffices point : ∃ (ys : List ExpandedRow) (i width : Nat), capturedRows (some path) deps ys = out ∧ ys[i]? = some (align r width) by
    obtain ⟨ys,i,w,rfl,idx⟩ := point
    exact ⟨ys,i,w,rfl,idx,Parser.Family.Fragment.site_iff.mpr ⟨_,idx,rfl⟩⟩
  have source := root_read hit
  obtain ⟨order,run,eq⟩ := h
  cases plan : blocks prep trees <;> rw [plan] at run
  · obtain ⟨perm,_⟩ := Parser.Family.Fragment.unspliced run
    have mem : r ∈ (leaves trees).toArray.toList := List.mem_of_getElem? source
    obtain ⟨i,look⟩ := List.mem_iff_getElem?.mp (perm.mem_iff.mpr mem)
    exact ⟨_,i,padding r.text,eq,by simpa [align] using look⟩
  · obtain ⟨items,rfl,perm⟩ := Parser.Family.Fragment.placed run
    obtain ⟨at_,mem,idx⟩ := List.mem_map.mp (perm.mem_iff.mpr (root_mem hit plan))
    obtain ⟨i,look⟩ := List.mem_iff_getElem?.mp mem
    let rs := (leaves trees).toArray
    have read : rs[at_.index.val]'at_.index.isLt = r := by
      rw [←idx] at source
      simpa [rs] using (List.getElem?_eq_some_iff.mp source).2
    refine ⟨_,i,(padding r.text+at_.shift).toNat,eq,?_⟩
    simp only [Vive.Surface.Frame.FamilyFragment.Body.render,Array.toList_map,List.getElem?_map,look,Option.map_some]
    change some (Placement.read rs at_) = _
    by_cases zero : at_.shift = 0 <;> simp [Placement.read,read,zero,align]

end ViveProofs.CoreSyntax.Composition.Template
