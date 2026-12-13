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

theorem group_render (schemas : Collection ms fs) (mark : marked '%' w) (render : Use → List String) :
    exitPart fs caller w render = .ok ts ↔ ∃ u, Chosen fs w u ∧ Contains caller u.frame ∧ ts = render u := by
  have hit : w.startsWith "%" := marked_iff.mpr mark
  simp only [exitPart,Text.isPrefixOf_eq,hit,if_true,bind_iff,resolve_iff schemas hit]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  have all : u.frame.fields.zipIdx.all (test caller u) ↔ Contains caller u.frame := by
    rw [List.all_eq_true,contains_iff]
  unfold test at all
  split <;> simp_all [bind,Except.bind,pure,Except.pure] <;> exact eq_comm

theorem group_exit (schemas : Collection ms fs) (mark : marked '%' w) :
    exitPart fs caller w = .ok ts ↔ ∃ u, Chosen fs w u ∧ Contains caller u.frame ∧ ts = tokens u := by
  simp only [group_render schemas mark,tokens_eq]

end ViveProofs.CoreSyntax.Schemas
