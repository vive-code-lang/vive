-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Defaults
import ViveProofs.Wire.Component

/-! Projecting a catalog can insert a private column name at an
    operand. The replacement and its surrounding slices stay on one row. -/
namespace ViveProofs.Parser.Family.Lines
open Vive.Surface.Frame FamilyFragment

private def Symbols (slots : List ColumnSlot) := ∀ s ∈ slots, Single s.symbol

private theorem slice (h : Single src) (first width : Nat) (positions : SourcePositions src) :
    Single (sourceSlice src first width positions) := by
  rw [sourceSlice,SourcePositions.suffix,Text.window_eq]
  unfold Single
  rw [take_eq]
  exact fun hit => h.drop first (List.mem_of_mem_take hit)

private theorem component (key) : Single (Vive.Identifier.component key) :=
  fun h => (by unfold Wire.Component.NameChar; decide : ¬Wire.Component.NameChar '\n') (Wire.Component.alphabet h)

private theorem tuple_single (stem : Single root) (value : Single text) (entry : LocalKey) :
    Single (tupleSlots root text entry parts).1 := by
  simp only [tupleSlots,List.forIn_eq_foldlM,Id.run,pure_bind,bind,pure,Functor.map,←List.foldl_eq_foldlM]
  refine Single.append ?_ (value.drop _)
  apply List.foldlRecOn (motive := fun v : ForInStep (MProd _ (MProd _ String)) => Single v.value.snd.snd)
  · exact (by decide : Single "")
  intro v clean pair _
  cases v with
  | done => exact clean
  | yield v =>
    dsimp only
    exact (clean.append (slice value _ _ _)).append
      ((stem.append (by decide : Single "_")).append (number _))

private theorem projectRow_single (h : Single row.text) (left : Symbols outer) (right : Symbols inner)
    (stem : Single root) : Single (projectRow row outer inner sep root joined).text := by
  simp only [projectRow,List.forIn_eq_foldlM,Id.run,pure_bind]
  split <;> try exact h
  split <;> try exact h
  simp only [bind,pure,Functor.map,←List.foldl_eq_foldlM]
  refine Single.append ?_ (h.drop _)
  apply List.foldlRecOn (motive := fun v : ForInStep (MProd ExpandedRow (MProd _ _)) => Single v.value.fst.text)
  · exact (by decide : Single "")
  intro v clean edit _
  cases v with
  | done => exact clean
  | yield v =>
    have prefix_ := clean.append (slice h v.snd.snd (edit.start-v.snd.snd) (SourcePositions.build row.text))
    have original := prefix_.append (slice h edit.start edit.inserted (SourcePositions.build row.text))
    dsimp only
    split <;> try exact original
    split
    · exact prefix_.append (tuple_single ((stem.append (by decide : Single "T")).append (component _))
        (slice h _ _ _) _)
    split <;> try exact original
    rename_i slot found
    have roles : Symbols (if edit.start+1 < sep then inner else outer) := by split <;> assumption
    have valid := roles _ (List.mem_of_find?_eq_some found)
    apply prefix_.append
    split
    · exact ((by decide : Single "{").append valid).append (by decide : Single "}")
    · exact valid

private theorem source (h : OutputRows rows) (j : Nat) : Single rows.toArray[j]!.text := by
  by_cases ok : j < rows.toArray.size
  · rw [getElem!_pos rows.toArray j ok]
    apply h
    simp
  · rw [getElem!_neg rows.toArray j ok]
    exact (by decide : Single "")

private theorem push {out : Array ExpandedRow} (h : OutputRows out.toList) (one : Single r.text) :
    OutputRows (out.push r).toList := by
  rw [show (out.push r).toList = out.toList ++ [r] by simp]
  exact h.append (by simpa [OutputRows] using one)

private theorem emitted (h : Single row.text) (left : Symbols outer) (right : Symbols inner) :
    Single (if inner.isEmpty then row else projectRow row outer inner sep).text := by
  split
  · exact h
  · exact projectRow_single h left right (by decide : Single "")

private theorem Symbols.cons (known : Symbols slots) (value : Single slot.symbol) : Symbols (slot :: slots) :=
  List.forall_mem_cons.mpr ⟨value,known⟩

private theorem prefixName (address : List Nat) :
    Single (privateStem ++ "P_" ++ String.intercalate "_" (address.map toString) ++ "_") := by
  have ns : Written (address.map toString) := by
    intro _ mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact number j
  exact ((by decide : Single (privateStem ++ "P_")).append
    (ns.join (by decide : Single "_"))).append (by decide : Single "_")

private theorem symbol (addr : List Nat) (braced quoted : Bool) (key : String) :
    Single (privateStem ++ "P_" ++ String.intercalate "_" (addr.map toString) ++ "_" ++
      (if braced then "H" else "N") ++ (if quoted then "Q" else "S") ++ Vive.Identifier.component key) := by
  refine (((prefixName addr).append ?_).append ?_).append (component key)
  · split <;> decide
  · split <;> decide

private abbrev State := MProd Nat (MProd (Array ExpandedRow) (List ColumnSlot))

private def Good (v : State) := OutputRows v.snd.fst.toList ∧ Symbols v.snd.snd

private theorem Good.emitted (h : Good v) : OutputRows v.snd.fst.toList := h.1

private theorem Good.header (slots : Symbols v.snd.snd)
    (extend : Symbols v.snd.snd → OutputRows v.snd.fst.toList) : Good v := ⟨extend slots,slots⟩

theorem projectInputs_single (h : OutputRows rows) : OutputRows (projectInputs u rows active) := by
  simp only [projectInputs,Std.Range.forIn_eq_forIn_range',List.forIn_eq_foldlM,Id.run,pure_bind]
  split <;> try exact h
  simp only [bind,pure,Functor.map,←List.foldl_eq_foldlM]
  apply Good.emitted
  apply List.foldlRecOn (motive := fun v : ForInStep State => Good v.value)
  · simp [Good,OutputRows,Symbols]
  intro v prev i _
  cases v with
  | done => exact prev
  | yield v =>
    have one := source h i
    have prior : Symbols (v.snd.snd.dropWhile (·.indent ≥ FamilyBody.padding rows.toArray[i]!.text)) :=
      fun _ mem => prev.2 _ (List.dropWhile_subset _ mem)
    dsimp only
    split
    · exact prev
    split
    · split
      · split
        · split
          · apply Good.header
            · dsimp only
              apply List.foldlRecOn (motive := fun st : ForInStep (List ColumnSlot) => Symbols st.value)
              · exact prior
              intro st known pair _
              cases st with
              | done => exact known
              | yield st =>
                dsimp only
                split <;> try exact known
                split <;> try exact known
                exact known.cons (symbol _ _ _ _)
            · intro inner
              dsimp only
              apply List.foldlRecOn (motive := fun out : ForInStep (Array ExpandedRow) => OutputRows out.value.toList)
              · exact prev.1
              intro out saved j _
              cases out with
              | done => exact saved
              | yield out => exact push saved (projectRow_single (source h j) prior inner (prefixName _))
          · exact ⟨push prev.1 one,prior⟩
        · exact ⟨push prev.1 one,prior⟩
      · exact ⟨push prev.1 (emitted one prior prior),prior⟩
    · exact ⟨push prev.1 (emitted one prev.2 prev.2),prev.2⟩

end ViveProofs.Parser.Family.Lines
