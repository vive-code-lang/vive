-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotType
import Vive.Core.ValueInputs
import Vive.Core.Check.SlotDeclarations

namespace Vive.Core.Check

/-- Include both spellings when a private binding renames a slot. -/
private def changedNames (seen : Std.HashSet String) : List String → List String → Std.HashSet String
  | x::xs,y::ys => changedNames (if x == y then seen else (seen.insert x).insert y) xs ys
  | _,_ => seen

private theorem unchanged_position {a b : List String} (len : a.length = b.length)
    (absent : k ∉ changedNames seen a b) : k ∉ seen ∧ a.idxOf k = b.idxOf k := by
  induction a generalizing seen b with
  | nil => cases b <;> simp_all [changedNames]
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [changedNames] at absent
      obtain ⟨before,tail⟩ := ih len absent
      by_cases same : x = y
      · subst y
        exact ⟨by simpa using before, by simp [List.idxOf_cons,tail]⟩
      · simp [same,Std.HashSet.mem_insert] at before
        obtain ⟨ny,nx,ok⟩ := before
        exact ⟨ok, by simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr nx,beq_eq_false_iff_ne.mpr ny,tail]⟩

private abbrev samePosition (working declared : List String) (name : String) :=
  working.idxOf name == declared.idxOf name

private abbrev withPositions (working declared : List String) (_ : working.length = declared.length)
    (_count : Nat) (read : (String → Bool) → α) := read (samePosition working declared)

/-- A name absent from both sides of every rename keeps its first position. -/
@[inline] private def withEdits (working declared : List String) (_ : working.length = declared.length)
    (count : Nat) (read : (String → Bool) → α) :=
  if count ≤ 8 then read (samePosition working declared)
  else
    let changed := changedNames {} working declared
    read fun k => !changed.contains k || samePosition working declared k

@[csimp] private theorem withPositions_eq : @withPositions = @withEdits := by
  funext α working declared aligned count read
  unfold withPositions withEdits
  split
  · rfl
  apply congrArg read
  funext k
  by_cases hit : (changedNames {} working declared).contains k
  · simp [hit]
  · simp [samePosition, (unchanged_position aligned hit).2]

/-- A private input or staged result may change a formal's visible name.
    All working names must be unique and a declared loan must still
    designate its original slot. This also covers reified declarations. -/
def checkWorkingNames (d : Proc) : Result Unit := do
  if d.valueInputs.isEmpty && d.stagedResults.isEmpty then return
  unless ValueInputs.validStaging d do
    throw "staged result conflicts with a retained value parameter"
  let working := ValueInputs.workingNames d
  Identifier.distinct "slot name in procedure body" working
  let roots := d.slots.flatMap Slot.roots
  if roots.isEmpty then return
  let declared := d.slots.map (·.name)
  have aligned : working.length = declared.length := by
    simp [working,declared,ValueInputs.workingNames,Proc.slots]
  withPositions working declared aligned roots.length fun unchanged =>
    roots.forM fun parent => do
      unless unchanged parent do throw s!"private binding redirects loan origin '{parent}'"

/-- Check declarations introduced while resolving a body. Existing slots
    are in scope for name and origin lookup. -/
def checkIssued (p : Program) (d : Proc) (added : List Slot) : Result Unit := do
  if added.isEmpty then return
  Identifier.distinct "slot name" (d.slots.map (·.name))
  checkWorkingNames d
  let find := findDecl? p.records Record.name
  checkPositions find d added
  checkInitialLocals find d added
  added.forM fun s => (checkSlotType p d.params s.ty).mapError fun why => s!"generated slot '{s.name}': {why}"

end Vive.Core.Check
