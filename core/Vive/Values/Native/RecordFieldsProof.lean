import Vive.Values.Reference.Operations

namespace Vive.Values.Native.RecordFields
open Reference

private def scatter (s : Slots) (entries : List (Nat × Value)) : Slots :=
  entries.foldl (fun frame e => frame.set! e.1 (some e.2)) s

private theorem scatter_away (s : Slots) (entries : List (Nat × Value))
    (away : i ∉ entries.map Prod.fst) : (scatter s entries)[i]? = s[i]? := by
  induction entries generalizing s with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨j, x⟩ := entry
    simp only [List.map_cons, List.mem_cons, not_or] at away
    change (scatter (s.set! j (some x)) rest)[i]? = s[i]?
    rw [ih _ away.2]
    simp [Array.set!_eq_setIfInBounds, Ne.symm away.1]

private theorem scatter_member (s : Slots) (entries : List (Nat × Value))
    (unique : (entries.map Prod.fst).Nodup) (member : (i, v) ∈ entries)
    (inside : i < s.size) : (scatter s entries)[i]? = some (some v) := by
  induction entries generalizing s with
  | nil => simp at member
  | cons entry rest ih =>
    obtain ⟨j, x⟩ := entry
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp member with same | inRest
    · cases same
      change (scatter (s.set! i (some v)) rest)[i]? = some (some v)
      rw [scatter_away _ _ unique.1]
      simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside]
    · apply ih _ unique.2 inRest
      simpa [Array.set!_eq_setIfInBounds] using inside

/-- Opening exposes the original resident in each distinct field slot,
    including the same allocation identity and payload. -/
theorem unpack_resident (record : liveAt s root = .ok (.record values))
    (unique : ((fields.zip values).map Prod.fst).Nodup)
    (member : (i, v) ∈ fields.zip values) (inside : i < s.size) :
    ∃ out, runOp policy s mem (.unpack root fields) = .ok out ∧
      out.slots[i]? = some (some v) ∧ out.mem = mem := by
  let next := scatter (s.set! root none) (fields.zip values)
  refine ⟨⟨true, next, mem⟩, ?_, ?_, rfl⟩
  · simp [runOp, record, next, scatter, bind, Except.bind, pure, Except.pure]
  · apply scatter_member _ _ unique member
    simpa [Array.set!_eq_setIfInBounds] using inside

/-- Opening makes the original record slot vacant. -/
theorem unpack_parks_root (record : liveAt s root = .ok (.record values))
    (apart : root ∉ (fields.zip values).map Prod.fst) (inside : root < s.size) :
    ∃ out, runOp policy s mem (.unpack root fields) = .ok out ∧
      out.slots[root]? = some none := by
  let next := scatter (s.set! root none) (fields.zip values)
  refine ⟨⟨true, next, mem⟩, ?_, ?_⟩
  · simp [runOp, record, next, scatter, bind, Except.bind, pure, Except.pure]
  · change (scatter (s.set! root none) (fields.zip values))[root]? = some none
    rw [scatter_away _ _ apart]
    simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt inside]

private theorem clear_size (s : Slots) (fields : List Nat) :
    (fields.foldl (fun a i => a.set! i none) s).size = s.size := by
  induction fields generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simpa [List.foldl_cons, Array.set!_eq_setIfInBounds] using ih (s.set! i none)

/-- A closing pack returns the current residents in field order, even when
    the body replaced an owner. Reassembly leaves allocation state unchanged. -/
theorem pack_current (gather : fields.mapM (liveAt s) = .ok values) (inside : root < s.size) :
    ∃ out, runOp policy s mem (.pack root fields) = .ok out ∧
      out.slots[root]? = some (some (.record values)) ∧ out.mem = mem := by
  let cleared := fields.foldl (fun a i => a.set! i none) s
  refine ⟨⟨true, cleared.set! root (some (.record values)), mem⟩, ?_, ?_, rfl⟩
  · simp [runOp, gather, cleared, bind, Except.bind, pure, Except.pure]
  · have fits : root < cleared.size := by
      change root < (fields.foldl (fun a i => a.set! i none) s).size
      rw [clear_size]
      exact inside
    simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt fits]

end Vive.Values.Native.RecordFields
