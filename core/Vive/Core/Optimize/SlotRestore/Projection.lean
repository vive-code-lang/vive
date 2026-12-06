-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model

namespace Vive.Core.SlotRestore

/-- Logical location of a store. Packing follows it into an enclosing
    product and unpacking takes it out again. -/
structure Holder where
  slot : Nat
  fields : List Nat := []
  deriving DecidableEq

/-- The original element and its first-level projections all start in
    the take's output. Position zero represents the whole slot. -/
def Holder.part (slot : Nat) : Nat → Holder
  | 0 => ⟨slot,[]⟩
  | j+1 => ⟨slot,[j]⟩

def Holder.relocated? (h : Holder) : Op → Option Holder
  | .pack dst fields => do
    let j ← fields.findIdx? (· == h.slot)
    return ⟨dst,j :: h.fields⟩
  | .unpack src fields => do
    guard (src == h.slot)
    let j :: rest := h.fields | none
    let dst ← fields[j]?
    guard (!(fields.drop (j+1)).contains dst)
    return ⟨dst,rest⟩
  | _ => none

def Holder.after? (h : Holder) (op : Op) (ok : Bool) :=
  if CallFrame.keeps {} h.slot ok op then some h else if ok then h.relocated? op else none

/-- Returning an octet loan leaves the descriptor in its original
    place. Edits went straight to its separately allocated bytes. -/
def Holder.payload? (h : Holder) (op : Op) (ok : Bool) :=
  match op with
  | .returnOctets _ src _ => if h == Holder.mk src [] then some h else h.after? op ok
  | _ => h.after? op ok

private abbrev Positions := Std.HashMap Nat Nat

/-- A pack follows the first occurrence of an input. An unpack
    leaves only the last write to each output visible. -/
private def indexFields (first : Bool) (fields : List Nat) (i : Nat) (m : Positions) : Positions :=
  match fields with
  | [] => m
  | slot::rest => indexFields first rest (i+1) (if first then m.insertIfNew slot i else m.insert slot i)

private def positions (first : Bool) (fields : List Nat) :=
  indexFields first fields 0 (.emptyWithCapacity fields.length)

private theorem covers (first : Bool) (fields : List Nat) (i : Nat) (m : Positions) (slot : Nat) :
    (indexFields first fields i m).contains slot = (fields.contains slot || m.contains slot) := by
  induction fields generalizing i m with
  | nil => simp [indexFields]
  | cons f fs rest =>
    rw [indexFields,rest,List.contains_cons]
    split <;> simp only [Std.HashMap.contains_insert,Std.HashMap.contains_insertIfNew]
    all_goals
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,beq_iff_eq,eq_comm (a := f),or_assoc,or_left_comm]

private theorem firstIndex (fields : List Nat) (i : Nat) (m : Positions) (slot : Nat) :
    (indexFields true fields i m)[slot]? = (m[slot]? <|> (fields.findIdx? (· == slot)).map (i + ·)) := by
  induction fields generalizing i m with
  | nil => simp [indexFields]
  | cons f fs rest =>
    rw [indexFields,if_pos rfl,rest,Std.HashMap.getElem?_insertIfNew,List.findIdx?_cons]
    by_cases e : f = slot
    · subst f
      cases h : m[slot]? <;> simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,h]
    · cases fs.findIdx? (· == slot) <;> simp [e,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem pastIndex (fields : List Nat) (m : Positions) (prior : j < i) (slot : Nat) :
    (indexFields false fields i m)[slot]? = some j ↔ m[slot]? = some j ∧ slot ∉ fields := by
  induction fields generalizing i m with
  | nil => simp [indexFields]
  | cons f fs rest =>
    simp only [indexFields,Bool.false_eq_true,↓reduceIte]
    rw [rest _ (by omega),Std.HashMap.getElem?_insert]
    by_cases e : f = slot
    · simp [e,show i ≠ j by omega]
    · simp [e,Ne.symm e]

private theorem lastIndex (fields : List Nat) (i : Nat) (m : Positions) (hit : fields[j]? = some slot) :
    (indexFields false fields i m)[slot]? = some (i+j) ↔ slot ∉ fields.drop (j+1) := by
  induction fields generalizing i m j with
  | nil => simp at hit
  | cons f fs rest =>
    simp only [indexFields,Bool.false_eq_true,↓reduceIte,List.drop_succ_cons]
    cases j with
    | zero =>
      cases Option.some.inj hit
      rw [pastIndex _ _ (by omega)]
      simp
    | succ k =>
      rw [show i+(k+1)=i+1+k by omega]
      exact rest _ _ hit

private def packed (dst : Nat) (ok : Bool) (m : Positions) (h : Holder) : Option Holder :=
  match m[h.slot]? with
  | none => if h.slot == dst then none else some h
  | some j => if ok then some ⟨dst,j :: h.fields⟩ else none

private def unpacked (src : Nat) (ok : Bool) (m : Positions) (fields : Array Nat)
    (h : Holder) : Option Holder :=
  if src == h.slot then do
    guard ok
    let j :: rest := h.fields | none
    let dst ← fields[j]?
    guard (m[dst]? == some j)
    return ⟨dst,rest⟩
  else if m.contains h.slot then none else some h

-- Keep a single loop for all other instructions.
private def ordinary (op : Op) (ok : Bool) (origins : Array (Option Holder)) :=
  origins.map fun h => h.bind (·.payload? op ok)

/-- Prepare one inverse index for the whole vacancy. -/
private def trackFields (op : Op) (ok : Bool) (origins : Array (Option Holder)) :=
  let run (step : Holder → Option Holder) := origins.map fun h => h.bind step
  match op with
  | .pack dst fields => run (packed dst ok (positions true fields))
  | .unpack src fields => run (unpacked src ok (positions false fields) fields.toArray)
  | _ => ordinary op ok origins

private theorem covers_fields (first : Bool) (fs : List Nat) (i : Nat) :
    (positions first fs).contains i = fs.contains i := by
  simp [positions,covers]

private theorem pack_eq (dst : Nat) (fs : List Nat) (h : Holder) :
    packed dst ok (positions true fs) h = h.payload? (.pack dst fs) ok := by
  have hit : (positions true fs)[h.slot]? = fs.findIdx? (· == h.slot) := by
    simp [positions,firstIndex]
  have present := covers_fields true fs h.slot
  rw [Std.HashMap.contains_eq_isSome_getElem?] at present
  change _ = if !(dst::fs).contains h.slot then some h else if ok then h.relocated? (.pack dst fs) else none
  rw [List.contains_cons,←present]
  unfold packed
  cases loc : (positions true fs)[h.slot]? <;> simp [Holder.relocated?,←hit,loc]

private theorem unpack_eq (src : Nat) (fs : List Nat) (h : Holder) :
    unpacked src ok (positions false fs) fs.toArray h = h.payload? (.unpack src fs) ok := by
  change _ = if !(src::fs).contains h.slot then some h else if ok then h.relocated? (.unpack src fs) else none
  by_cases same : h.slot = src
  · subst src
    cases ok <;> simp [unpacked,Holder.relocated?,guard]
    cases h.fields <;> simp
    next j rest =>
      cases hit : fs[j]? <;> simp [hit]
      next dst =>
        have last : (positions false fs)[dst]? = some j ↔ dst ∉ fs.drop (j+1) := by
          simpa [positions] using lastIndex fs 0 (.emptyWithCapacity fs.length) hit
        simp [last]
  · simp [unpacked,Holder.relocated?,guard,failure,covers_fields,same,Ne.symm same]

private theorem trackFields_eq (op : Op) (ok : Bool) (origins : Array (Option Holder)) :
    trackFields op ok origins = origins.map fun h => h.bind (·.payload? op ok) := by
  unfold trackFields
  split
  · rw [funext (pack_eq _ _)]
  · rw [funext (unpack_eq _ _)]
  · rfl

private def unchanged (op : Op) (ok : Bool) : Bool :=
  match Range.writtenSlots ok op with | some [] => true | _ => false

/-- Share the input on read-only edges. A whole element has one origin
    to follow. A product can amortize the index over all its projections. -/
def project (op : Op) (ok : Bool) (origins : Array (Option Holder)) :=
  if unchanged op ok then origins else
    if origins.size == 1 then ordinary op ok origins else trackFields op ok origins

private theorem unchanged_payload (h : Holder) (stable : unchanged op ok) :
    h.payload? op ok = some h := by
  have empty : Range.writtenSlots ok op = some [] := by
    unfold unchanged at stable
    split at stable <;> simp_all
  have holds : CallFrame.keeps {} h.slot ok op := by
    unfold CallFrame.keeps
    split
    · simp [Range.writtenSlots] at empty
      simp [empty]
    · simp [Range.writtenSlots] at empty
    · simp [empty]
  have saved : h.after? op ok = some h := by simp [Holder.after?, holds]
  unfold Holder.payload?
  split <;> simp [saved]

theorem project_eq (op : Op) (ok : Bool) (origins : Array (Option Holder)) :
    project op ok origins = origins.map (fun place => place.bind (·.payload? op ok)) := by
  unfold project
  split
  · rename_i same
    have stay : (fun place : Option Holder => place.bind (·.payload? op ok)) = id := by
      funext place
      cases place <;> simp [unchanged_payload _ same]
    rw [stay, Array.map_id]
  · split
    · rfl
    · exact trackFields_eq _ _ _

end Vive.Core.SlotRestore
