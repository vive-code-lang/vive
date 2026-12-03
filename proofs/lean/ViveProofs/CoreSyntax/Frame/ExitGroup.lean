-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Entry

/-! A frame in an exit refers to every original field at the
    corresponding brand and position in the caller. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use spell exitPart)
open Vive.FrameCalls (Slot Proc)
open Vive.SourceSlots (Field)
open Header (bind_iff)

def Contains (caller : Proc) (f : Frame) :=
  ∀ (i : Nat) x, f.fields[i]? = some x → slotAt f i x ∈ caller.slots

private def test (caller : Proc) (u : Use) (pair : Field × Nat) :=
  caller.slots.any fun s => s.name == pair.1.name && s.brand == some (u.frame.name,pair.2)

private theorem test_iff (caller : Proc) (u : Use) (x : Field) (i : Nat) :
    test caller u (x,i) ↔ slotAt u.frame i x ∈ caller.slots := by
  rw [test,List.any_eq_true]
  simp only [Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨_,_⟩,mem,rfl,rfl⟩; exact mem
  · intro mem
    exact ⟨_,mem,rfl,rfl⟩

private theorem contains_iff (caller : Proc) (u : Use) :
    (∀ pair ∈ u.frame.fields.zipIdx, test caller u pair) ↔ Contains caller u.frame := by
  constructor
  · intro h i x at_
    exact (test_iff ..).mp (h (x,i) (List.mem_zipIdx_iff_getElem?.mpr at_))
  · rintro h ⟨x,i⟩ mem
    exact (test_iff ..).mpr (h i x (List.mem_zipIdx_iff_getElem?.mp mem))

private def useField (caller : Proc) (u : Use) (err : String) (pair : Field × Nat) : Except String String := do
  unless test caller u pair do throw err
  return spell u pair.1

private theorem read (caller : Proc) (u : Use) (items : List (Field × Nat)) :
    items.mapM (useField caller u w) = .ok ts ↔
      (∀ pair ∈ items, test caller u pair) ∧ (items.map Prod.fst).map (spell u) = ts := by
  induction items generalizing ts with
  | nil => simp [pure,Except.pure]
  | cons hd tail ih =>
    simp only [List.mapM_cons,bind_iff,ih,pure,Except.pure,Except.ok.injEq,List.forall_mem_cons,List.map_cons]
    cases hit : test caller u hd <;> simp [useField,hit,and_assoc,pure,Except.pure,bind,Except.bind]

private theorem checked (caller : Proc) (u : Use) :
    u.frame.fields.zipIdx.mapM (useField caller u w) = .ok ts ↔ Contains caller u.frame ∧ ts = tokens u := by
  rw [read,contains_iff,List.zipIdx_map_fst]
  change (_ ∧ u.entry.tokens = ts) ↔ _
  rw [packed_eq]
  exact and_congr_right fun _ => eq_comm

theorem group_exit (schemas : Collection ms fs) (mark : marked '%' w) :
    exitPart fs caller w = .ok ts ↔ ∃ u, Chosen fs w u ∧ Contains caller u.frame ∧ ts = tokens u := by
  have hit : w.startsWith "%" := marked_iff.mpr mark
  simp only [exitPart,hit,if_true,bind_iff,resolve_iff schemas hit]
  change (∃ u, Chosen fs w u ∧ u.frame.fields.zipIdx.mapM (useField caller u _) = .ok ts) ↔ _
  simp only [checked]

end ViveProofs.CoreSyntax.Schemas

