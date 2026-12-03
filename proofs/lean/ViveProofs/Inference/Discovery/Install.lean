-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Agenda
import ViveProofs.Inference.Discovery.Slots

/-! Discovery copies selected types back into the original store.
    Installation is a decision procedure for the original annotations
    together with exactly the permitted conclusions of discovery.
    Its result depends on the indexed signature slots. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Traversal

def OpenSlot (q : Problem) (i : Var) := ∃ h : i < q.store.forest.nodes.size, q.store.forest.nodes[i].type = none

def Installed (q : Problem) (ds : Array Decl) (forced : Var → Ty → Prop) (σ : Assignment) :=
  Model q.store σ ∧ ∀ i t, OpenSlot q i → Permits q ds i t → forced i t → σ i = t

/-- An installed signature occupies the original cells with additional
    equations. All other fields of the problem come from the caller. -/
def Installs (q : Problem) (meaning : Meaning) : EStateM.Result String Problem Unit → Prop
  | .ok _ z => z = {q with store := z.store} ∧ z.store.size = q.store.size ∧ Represents z.store meaning
  | .error .. => ¬∃ σ, meaning σ

theorem Installs.congr (h : Installs q p result) (same : ∀ σ, p σ ↔ r σ) : Installs q r result := by
  have eq : p = r := funext fun σ => propext (same σ)
  exact eq ▸ h

theorem Installs.success_iff (h : Installs q meaning result) :
    (∃ z, result = .ok () z) ↔ ∃ σ, meaning σ := by
  cases result with
  | error => exact ⟨by simp, fun m => (h m).elim⟩
  | ok u z => exact ⟨fun _ => h.2.2.satisfiable, fun _ => ⟨z, rfl⟩⟩

private abbrev Item := Variable × Var

private def choice (q : Problem) (ds : Array Decl) (forest : Forest) (item : Item) :=
  if item.1.type.isNone then (reported forest item.2).filter (eligible q.env (resourceSlots q ds) item.2) else none

private def applySlot (p : Item → Option Ty) (item : Item) : Solve Unit :=
  match p item with
  | some t => specify (Site.atPosition 1 1) item.2 t
  | none => pure ()

private theorem install_sequence (q : Problem) (ds : Array Decl) (forest : Forest) :
    install q (resourceSlots q ds) forest =
      sequence (applySlot (choice q ds forest)) q.store.forest.nodes.zipIdx.toList := by
  rw [← forIn_sequence]
  unfold install
  dsimp only
  congr 2
  funext p _
  rcases p with ⟨v, n⟩
  unfold applySlot choice reported observedType
  dsimp only
  split <;> try rfl
  cases (Unification.cell forest.nodes (forest.find n).index).type <;> try rfl
  rename_i t
  simp only [Option.filter]
  cases eligible q.env (resourceSlots q ds) n t <;> rfl

private def contains (p : Item → Option Ty) (xs : List Item) (σ : Assignment) :=
  ∀ item ∈ xs, ∀ ty, p item = some ty → σ item.2 = ty

private theorem applySlot_correct (slots : Item → Option Ty) (x : Item) (h : Represents q.store prior)
    (slot : x.2 < q.store.size) :
    Installs q (fun σ => prior σ ∧ ∀ ty, slots x = some ty → σ x.2 = ty) (applySlot slots x q) := by
  unfold applySlot
  cases hit : slots x with
  | none =>
    have info : Installs q prior (.ok () q) := ⟨rfl, rfl, h⟩
    exact info.congr (by simp)
  | some t =>
    have decision := h.solve (.exact x.2 t) slot
    have same (σ) : (prior σ ∧ σ x.2 = t) ↔ (prior σ ∧ ∀ ty, some t = some ty → σ x.2 = ty) := by simp
    apply Installs.congr (p := fun σ => prior σ ∧ σ x.2 = t) _ same
    dsimp only
    unfold specify equate
    cases e : q.store.solve (.exact x.2 t) with
    | error => rw [e] at decision; exact decision
    | ok s => rw [e] at decision; exact ⟨rfl, decision⟩

private theorem sequence_correct (slots : Item → Option Ty) (xs : List Item) (h : Represents q.store prior)
    (allocated : ∀ x ∈ xs, x.2 < q.store.size) :
    Installs q (fun σ => prior σ ∧ contains slots xs σ) (sequence (applySlot slots) xs q) := by
  induction xs generalizing q prior with
  | nil =>
    have info : Installs q prior (.ok () q) := ⟨rfl, rfl, h⟩
    exact info.congr (by simp [contains])
  | cons x xs ih =>
    have step := applySlot_correct slots x h (allocated x (by simp))
    change Installs _ _ (EStateM.bind (applySlot slots x) (fun _ => sequence (applySlot slots) xs) q)
    unfold EStateM.bind
    cases e : applySlot slots x q with
    | error =>
      rw [e] at step
      exact fun ⟨σ, sat, ok⟩ => step ⟨σ, sat, ok x (by simp)⟩
    | ok _ z =>
      rw [e] at step
      obtain ⟨state, size, rep⟩ := step
      have rest := ih rep (fun a mem => size.symm ▸ allocated a (List.mem_cons_of_mem _ mem))
      have both := rest.congr (r := fun σ => prior σ ∧ contains slots (x :: xs) σ) (by
        simp [contains, and_assoc])
      change Installs _ _ (sequence (applySlot slots) xs z)
      cases e : sequence (applySlot slots) xs z <;> rw [e] at both
      · rename_i _ final
        have base := congrArg (fun s : Problem => {s with store := final.store}) state
        exact ⟨both.1.trans base, both.2.1.trans size, both.2.2⟩
      · exact both

private theorem index_slot (arr : Array α) (i : Nat) (bound : i < arr.size) : (arr[i], i) ∈ arr.zipIdx.toList := by
  have hit := Array.getElem_mem (xs := arr.zipIdx) (i := i) (by simp [bound])
  rw [Array.getElem_zipIdx, Nat.zero_add] at hit
  exact Array.mem_toList.mpr hit

private theorem slot_index {arr : Array α} (h : (v, i) ∈ arr.zipIdx.toList) : ∃ b : i < arr.size, v = arr[i] := by
  obtain ⟨_, b, eq⟩ := Array.mem_zipIdx (Array.mem_toList.mp h)
  exact ⟨by simpa using b, by simpa using eq⟩

private theorem choice_iff (q : Problem) (ds : Array Decl) (f : Forest) (v : Variable) (i : Var) (ty : Ty) :
    choice q ds f (v, i) = some ty ↔ v.type = none ∧ Permits q ds i ty ∧ reported f i = some ty := by
  by_cases open_ : v.type = none
  · simp [choice, open_, Option.filter_eq_some, eligible_iff, and_comm]
  · simp [choice, Option.isNone_iff_eq_none, open_]

def Report (f : Forest) (i : Var) (ty : Ty) := reported f i = some ty

theorem install_correct (valid : Valid q.store) (ds : Array Decl) (f : Forest) :
    Installs q (Installed q ds (Report f)) (install q (resourceSlots q ds) f q) := by
  rw [install_sequence]
  apply Installs.congr (sequence_correct _ _ (represents_model valid) ?_)
  · intro σ
    constructor
    · rintro ⟨sat, ok⟩
      refine ⟨sat, ?_⟩
      rintro i ty ⟨b, open_⟩ allow found
      exact ok _ (index_slot _ _ b) ty ((choice_iff ..).mpr ⟨open_, allow, found⟩)
    · rintro ⟨sat, ok⟩
      refine ⟨sat, ?_⟩
      rintro ⟨v, i⟩ mem t e
      obtain ⟨b, rfl⟩ := slot_index mem
      obtain ⟨open_, allow, found⟩ := (choice_iff ..).mp e
      exact ok i t ⟨b, open_⟩ allow found
  · rintro ⟨v, i⟩ mem
    exact (slot_index mem).choose

/-- This result holds regardless of the forms of the scanned bodies.
    The finer source theorem identifies the reported types from syntax. -/
theorem privateInputs_correct (valid : Valid q.store) (ds : Array Decl) :
    Installs q (Installed q ds (Report (discover q ds))) (privateInputs ds q) := by
  change Installs q _ ((if q.store.forest.nodes.any (·.type.isNone) then
    install q (resourceSlots q ds) (discover q ds) else pure ()) q)
  split
  · exact install_correct valid ds _
  · rename_i closed
    have none (i) (hole : OpenSlot q i) : False := by
      obtain ⟨b, open_⟩ := hole
      exact closed (Array.any_eq_true.mpr ⟨i, b, by simp [open_]⟩)
    have base : Installs q (Model q.store) (.ok () q) := ⟨rfl, rfl, represents_model valid⟩
    exact base.congr fun σ => ⟨fun sat => ⟨sat, fun i _ hole => (none i hole).elim⟩, And.left⟩

end ViveProofs.Inference.Discovery
