-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Contracts.Unique
import ViveProofs.Surface.Layout.Contracts.Numbers

/-! An independent structural check descends into the active payload.
    It is equivalent to the consumer’s checks on all generated rows. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

abbrev Test := Ty → Nat → Prop

def FieldsHold (test : Test) (fs : Array Field) (off : Nat) := ∀ f ∈ fs, test f.type (off+f.offset)

def Payloads (test : Test) (v : Values) (as : Array Arm) (off : Nat) :=
  ∀ a ∈ as, word v off = some a.ordinal.toUInt64 → FieldsHold test a.fields off ∧ Blank v off a.width (span as)

def Contents (test : Test) (v : Values) (shape : Form) (off : Nat) :=
  match shape with
  | .external => True
  | .number lo hi => Number v off lo hi
  | .record fs => FieldsHold test fs off
  | .tagged as => Number v off 0 (Int.ofNat (as.size-1)) ∧ Payloads test v as off

private theorem Contents.map (eq : ∀ t i, a t i → b t i) (h : Contents a v node off) : Contents b v node off := by
  cases node with
  | external | number => exact h
  | record fs => exact fun f m => eq _ _ (h f m)
  | tagged as =>
    refine ⟨h.1,?_⟩
    intro arm mem tag
    obtain ⟨all,zeros⟩ := h.2 arm mem tag
    exact ⟨fun f m => eq _ _ (all f m),zeros⟩

/-- A finite value check examines only the active variant of each
    nested alternative, including its otherwise unused words. -/
inductive Checked (e : TypeEnv) (v : Values) : Ty → Nat → Prop
  | node (child : Test) (proof : ∀ t i, child t i → Checked e v t i)
      (layer : Contents child v (form e ty) off) : Checked e v ty off

theorem checked_iff : Checked e v t off ↔ Contents (Checked e v) v (form e t) off := by
  constructor
  · rintro ⟨child,proof,body⟩
    exact body.map proof
  · exact fun body => .node _ (fun _ _ x => x) body

def Passed (e : TypeEnv) (edge : String) (v : Values) (t : Ty) :=
  ∀ off gs, accepts v (emitted e edge t off gs) ↔ (active v gs → Checked e v t off)

private theorem fields_check (each : ∀ f ∈ (fs : Array Field), Passed e edge v f.type) :
    accepts v (parts (emitted e edge) off gs fs) ↔ (active v gs → FieldsHold (Checked e v) fs off) := by
  rw [parts,accepts_flat]
  constructor
  · exact fun h on f m => (each f m _ _).mp (h f (Array.mem_toList.mpr m)) on
  · exact fun h f mem => (each f (Array.mem_toList.mp mem) _ _).mpr fun on => h on f (Array.mem_toList.mp mem)

private theorem arm_check (a : Arm) (each : ∀ f ∈ a.fields, Passed e edge v f.type) :
    accepts v (payload (emitted e edge) edge off width gs a) ↔
      (active v gs → word v off = some a.ordinal.toUInt64 → FieldsHold (Checked e v) a.fields off ∧ Blank v off a.width width) := by
  rw [payload,accepts_append,fields_check each,accepts_fill,active_selected]
  exact ⟨fun h on tag => ⟨h.1 ⟨on,tag⟩,h.2 ⟨on,tag⟩⟩,
    fun h => ⟨fun pair => (h pair.1 pair.2).1,fun pair => (h pair.1 pair.2).2⟩⟩

private theorem tagged_check (each : ∀ a ∈ (as : Array Arm), ∀ f ∈ a.fields, Passed e edge v f.type) :
    accepts v (variants (emitted e edge) edge off gs as) ↔
      (active v gs → Contents (Checked e v) v (.tagged as) off) := by
  rw [variants,accepts_append,accepts_restrict,accepts_flat]
  constructor
  · rintro ⟨range_,arms⟩ on
    exact ⟨range_ on,fun a m => (arm_check a (each a m)).mp (arms a (Array.mem_toList.mpr m)) on⟩
  · intro all
    exact ⟨fun act => (all act).1,fun a m => (arm_check a (each a (Array.mem_toList.mp m))).mpr
      fun on => (all on).2 a (Array.mem_toList.mp m)⟩

theorem under (h : Representation.Certified e) (edge : String) (vals : Values) (t : Ty) : Passed e edge vals t := by
  induction t using h.nesting.induction with
  | h t ih =>
    intro off gs
    rw [generated h edge,describe,checked_iff]
    cases shape : form e t with
    | external => simp [accepts,Contents]
    | number lo hi => exact accepts_restrict
    | record fs => exact fields_check (fun f m => ih _ (field_at shape m))
    | tagged as => exact tagged_check (fun a m _ f => ih _ (field_in shape m f))

/-- The real package range list is accepted by the runtime checker iff
    the supplied words meet the structural check at the given offset. -/
theorem checks_iff (h : Representation.Certified e) :
    (ranges e t off edge).all (·.accepts vals) ↔ Checked e vals t off := by
  rw [Array.all_eq_true_iff_forall_mem]
  have same := under h edge vals t off []
  simpa [active,accepts,emitted] using same

end ViveProofs.Surface.Layout.Contracts
