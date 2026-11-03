-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Storage.Reference

namespace Vive.Core.Loops.Storage.Directory

private def valueAt (words : Array UInt64) (i : Nat) := (words[i]?.getD 0).toNat

private theorem project_at (heads : Nat) (words : Array UInt64) (cells : Array (Option α)) (p : Nat) :
    (project heads words cells).edges[p]? =
      if p < heads then some (some (valueAt words p)) else
      if p-heads < cells.size then some (cells[p-heads]?.join.map (fun _ => valueAt words p)) else none := by
  unfold project
  by_cases head : p < heads
  · rw [List.getElem?_append_left (by simpa using head)]
    simp [List.getElem?_map,List.getElem?_range head,head,valueAt]
  · have past : heads ≤ p := by omega
    rw [List.getElem?_append_right (by simpa using past)]
    simp only [List.length_map,List.length_range,List.getElem?_map,head,if_false]
    by_cases cell : p-heads < cells.size
    · simp [cell,List.getElem?_range cell,valueAt,Nat.add_sub_of_le past]
    · simp [cell,List.getElem?_eq_none_iff.mpr (show (List.range cells.size).length ≤ p-heads by
        simp; omega)]

private theorem Source.other_cell {cells : Array (Option α)} (source : Source heads cells parent) (apart : parent ≠ heads+i)
    (value : Option α) : Source heads (cells.set! i value) parent := by
  cases source with
  | head h => exact .head h
  | @next j v live =>
    have distinct : i ≠ j := by omega
    apply Source.next (v := v)
    simpa [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne distinct] using live

/-- Apply the two real owner-word writes and the real sparse-cell update.
    The activated successor contains its new word. Deactivating a cell hides
    its physical free-list word from the live chain, whatever that word is. -/
theorem project_rewire (heads : Nat) (words : Array UInt64) (cells : Array (Option α))
    (source : Source heads cells parent) (cellFits : i < cells.size)
    (geometry : heads + cells.size ≤ words.size) (apart : parent ≠ heads+i)
    (parentWord nextWord : UInt64) (resident : Option α) :
    project heads ((words.set! parent parentWord).set! (heads+i) nextWord) (cells.set! i resident) =
      ⟨heads,((project heads words cells).edges.set parent (some parentWord.toNat)).set
        (heads+i) (resident.map (fun _ => nextWord.toNat))⟩ := by
  let changed := (words.set! parent parentWord).set! (heads+i) nextWord
  have parentFits := source.fits geometry
  have nextFits : heads+i < words.size := by omega
  have parentAt : changed[parent]? = some parentWord := by
    simp [changed,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm apart),parentFits]
  have nextAt : changed[heads+i]? = some nextWord := by
    simp [changed,Array.set!_eq_setIfInBounds,nextFits]
  have liveParent := (source.other_cell apart resident).read parentAt
  have oldParent := source.read (Array.getElem?_eq_getElem parentFits)
  have beforeParent := (List.getElem?_eq_some_iff.mp oldParent).1
  have beforeChild : heads+i < (project heads words cells).edges.length := by
    simp [project]; omega
  apply congrArg (Table.mk heads)
  apply List.ext_getElem?
  intro j
  change (project heads changed (cells.set! i resident)).edges[j]? =
    (((project heads words cells).edges.set parent (some parentWord.toNat)).set
      (heads+i) (resident.map (fun _ => nextWord.toNat)))[j]?
  by_cases isParent : j = parent
  · subst j
    rw [List.getElem?_set_ne (Ne.symm apart),List.getElem?_set_self beforeParent]
    exact liveParent
  · by_cases isChild : j = heads+i
    · subst j
      rw [List.getElem?_set_self (by simpa using beforeChild),project_at]
      have updated : (cells.set! i resident)[i]? = some resident := by
        simp [Array.set!_eq_setIfInBounds,cellFits]
      change (if heads+i < heads then _ else if heads+i-heads < (cells.set! i resident).size then _ else _) = _
      simp [Nat.not_lt_of_le (Nat.le_add_right heads i),Nat.add_sub_cancel_left,updated,
        valueAt,nextAt,changed,Array.set!_eq_setIfInBounds,cellFits,nextFits]
    · rw [List.getElem?_set_ne (Ne.symm isChild),List.getElem?_set_ne (Ne.symm isParent),
        project_at,project_at]
      have keep : valueAt changed j = valueAt words j := by
        simp [valueAt,changed,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne
          (Ne.symm isChild),Array.getElem?_setIfInBounds_ne (Ne.symm isParent)]
      change (if j < heads then some (some (valueAt changed j)) else _) = _
      by_cases head : j < heads
      · simp [head,keep]
      · have other : i ≠ j-heads := by omega
        simp [head,keep,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne other]

/-- Installing a checked new resident preserves the invariant with the
    same two stores in either source order. -/
theorem insert_physical {cells : Array (Option α)} (old : Valid (project heads words cells)) (source : Source heads cells parent)
    (geometry : heads + cells.size ≤ words.size) (target : words[parent]? = some next)
    (vacant : cells[i]? = some none) (representable : i+1 < UInt64.size) (value : α) :
    Valid (project heads ((words.set! (heads+i) next).set! parent (i+1).toUInt64)
      (cells.set! i (some value))) := by
  have fits := (Array.getElem?_eq_some_iff.mp vacant).1
  have empty : (project heads words cells).edges[heads+i]? = some none := by
    rw [project_at,if_neg (by omega),Nat.add_sub_cancel_left,if_pos fits,vacant]
    rfl
  have active := source.read target
  have apart : parent ≠ heads+i := by intro same; rw [same,empty] at active; cases active
  have commute : (words.set! (heads+i) next).set! parent (i+1).toUInt64 =
      (words.set! parent (i+1).toUInt64).set! (heads+i) next := by
    simp only [Array.set!_eq_setIfInBounds]
    exact Array.setIfInBounds_comm _ _ (Ne.symm apart)
  have one : (i+1).toUInt64.toNat = i+1 := Nat.mod_eq_of_lt representable
  rw [commute,project_rewire heads words cells source fits geometry apart,one]
  exact insert_valid old active empty

/-- Unlinking a resident before reusing the sparse cell removes its edge
    even when the vacated successor word is immediately used as a free link. -/
theorem remove_physical {cells : Array (Option α)} (old : Valid (project heads words cells)) (source : Source heads cells parent)
    (geometry : heads + cells.size ≤ words.size) (incoming : words[parent]? = some link)
    (linked : link.toNat = i+1) (live : cells[i]?.join = some value)
    (successor : words[heads+i]? = some next) (apart : parent ≠ heads+i) (free : UInt64) :
    Valid (project heads ((words.set! parent next).set! (heads+i) free) (cells.set! i none)) := by
  have fits : i < cells.size := by
    by_cases h : i < cells.size
    · exact h
    · rw [Array.getElem?_eq_none_iff.mpr (by omega)] at live; cases live
  have active := source.read incoming
  rw [linked] at active
  have child := (Source.next live : Source heads cells (heads+i)).read successor
  rw [project_rewire heads words cells source fits geometry apart]
  exact remove_valid old active child

/-- The producer's three checked mutations use exactly the owner words and
    occupancy arrays projected above. Each refusal returns the original
    frame and memory. -/
theorem store_word (owned : Reference.liveAt frame owner = .ok (.owner receipt words))
    (position : Reference.readArg frame index = .ok pos) (read : Reference.readArg frame val = .ok word) :
    Reference.runOp policy frame mem (.store owner index val) =
      if pos.toNat < words.size then
        .ok ⟨true,frame.set! owner (some (.owner receipt (words.set! pos.toNat word))),mem⟩
      else .ok ⟨false,frame,mem⟩ := by
  by_cases fits : pos.toNat < words.size <;>
    simp [Reference.runOp,owned,position,read,fits,Nat.not_le.mpr,Nat.le_of_not_gt,
      pure,bind,Except.bind,Except.pure]

theorem put_cell (indexed : Reference.readIndexed frame table = .ok (count,cells))
    (position : Reference.readArg frame index = .ok pos) (resident : Reference.liveAt frame elem = .ok value) :
    Reference.runOp policy frame mem (.sput table index elem) =
      match cells[pos.toNat]? with
      | some none => .ok ⟨true,(frame.set! elem none).set! table
          (some (.indexed (count+1) (cells.set! pos.toNat (some value)))),mem⟩
      | _ => .ok ⟨false,frame,mem⟩ := by
  cases atIndex : cells[pos.toNat]? with
  | none => simp [Reference.runOp,indexed,position,atIndex,pure,bind,Except.bind,Except.pure]
  | some occupant =>
    cases occupant <;> simp [Reference.runOp,indexed,position,resident,atIndex,pure,bind,Except.bind,Except.pure]

theorem take_cell (indexed : Reference.readIndexed frame table = .ok (count,cells))
    (position : Reference.readArg frame index = .ok pos) :
    Reference.runOp policy frame mem (.stake table index elem) =
      match cells[pos.toNat]?.join with
      | some value => .ok ⟨true,(frame.set! table (some (.indexed (count-1)
          (cells.set! pos.toNat none)))).set! elem (some value),mem⟩
      | none => .ok ⟨false,frame,mem⟩ := by
  cases atIndex : cells[pos.toNat]?.join <;>
    change cells[pos.toNat]?.bind id = _ at atIndex <;>
    simp [Reference.runOp,indexed,position,atIndex,pure,bind,Except.bind,Except.pure]

end Vive.Core.Loops.Storage.Directory
