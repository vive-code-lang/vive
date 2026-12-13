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

private theorem unique (f : Frame) : f.slots.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  have same := congrArg Slot.brand eq
  simp [Frame.slots,List.getElem_zipIdx] at same
  omega

private theorem consumed (xs ys : List Slot) (uniq : xs.Nodup) :
    (ys.foldl List.erase xs).isEmpty ↔ xs ⊆ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons,ih _ (uniq.erase y)]
    constructor
    · intro h x mem
      by_cases eq : x = y
      · simp [eq]
      · exact List.mem_cons_of_mem y (h (uniq.mem_erase_iff.mpr ⟨eq,mem⟩))
    · intro h x mem
      obtain ⟨ne,m⟩ := uniq.mem_erase_iff.mp mem
      exact (List.mem_cons.mp (h m)).resolve_left ne

theorem contains_iff (caller : Proc) (f : Frame) : f.present caller ↔ Contains caller f := by
  simp only [Frame.present,consumed _ _ (unique f)]
  constructor
  · intro h i x found
    have m : slotAt f i x ∈ f.slots := List.mem_map.mpr ⟨(x,i),List.mem_zipIdx_iff_getElem?.mpr found,rfl⟩
    exact (List.mem_filter.mp (h m)).1
  · intro h slot mem
    obtain ⟨⟨x,i⟩,pos,rfl⟩ := List.mem_map.mp mem
    exact List.mem_filter.mpr ⟨h i x (List.mem_zipIdx_iff_getElem?.mp pos),by simp⟩

theorem group_render (schemas : Collection ms fs) (mark : marked '%' w) (render : Use → List String) :
    exitPart fs caller w render = .ok ts ↔ ∃ u, Chosen fs w u ∧ Contains caller u.frame ∧ ts = render u := by
  have hit : w.startsWith "%" := marked_iff.mpr mark
  simp only [exitPart,Text.isPrefixOf_eq,hit,if_true,bind_iff,resolve_iff schemas hit]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  have all := contains_iff caller u.frame
  split <;> simp_all [bind,Except.bind,pure,Except.pure] <;> exact eq_comm

theorem group_exit (schemas : Collection ms fs) (mark : marked '%' w) :
    exitPart fs caller w = .ok ts ↔ ∃ u, Chosen fs w u ∧ Contains caller u.frame ∧ ts = tokens u := by
  simp only [group_render schemas mark,tokens_eq]

end ViveProofs.CoreSyntax.Schemas
