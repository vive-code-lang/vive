-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Possible

/-! Extracting the active rules preserves declaration order and
    alternative multiplicity in the grouped formal masks. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

private def Aligned (bits : Array Bool) (p : Available) (base : Nat) (xs : List Rule) :=
  ∀ i r, xs[i]? = some r → (bits[base + i]! ↔ Contains p r.2)

private theorem at_start (s : Summaries) (eq : rs.toList = flatten s) (sol : Solution rs bits) :
    Aligned bits (Possible s) 0 (flatten s) := by
  rintro i ⟨k,vs⟩ h
  rw [←eq,Array.getElem?_toList] at h
  rw [Nat.zero_add,sol.2 i (Array.getElem?_eq_some_iff.mp h).1,applies_iff h,equivalent eq]

private theorem level (rs : Rules) (i : Nat) (acc : List Nat) (h : Aligned bits p i (names name rs)) :
    pick bits i acc rs = (i+rs.length,acc.reverse ++ slots p rs) := by
  induction rs generalizing i acc with
  | nil => simp [pick,slots]
  | cons r t ih =>
    obtain ⟨pos,needs⟩ := r
    have first : bits[i]! ↔ Contains p needs := h 0 ((name,pos),needs) rfl
    have rest : Aligned bits p (i+1) (names name t) :=
      fun j v eq => by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (j+1) v eq
    rw [pick,ih _ _ rest]
    classical
    by_cases k : Contains p needs <;> simp [first,k,slots,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private def write (bits : Array Bool) (a : Nat × Plan) (r : String × Rules) :=
  let (i,slots) := pick bits a.1 [] r.2
  (i,(r.1,slots)::a.2)

private theorem assembled (s : Summaries) (a : Nat × Plan) (h : Aligned bits p a.1 (flatten s)) :
    (s.foldl (write bits) a).2.reverse = a.2.reverse ++ groups s p := by
  induction s generalizing a with
  | nil => simp [groups]
  | cons r rest ih =>
    obtain ⟨name,rs⟩ := r
    let rows := names name rs
    change Aligned bits p a.1 (rows ++ flatten rest) at h
    have one : Aligned bits p a.1 rows := by
      intro i row eq
      exact h _ _ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).1]; exact eq)
    have more : Aligned bits p (a.1 + rs.length) (flatten rest) := by
      intro i row eq
      have key := h (rows.length + i) row (by
        rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
        exact eq)
      simpa [rows,names,Nat.add_assoc] using key
    rw [List.foldl_cons,write,level rs a.1 [] one]
    dsimp only
    rw [ih _ more]
    simp [groups]

theorem extracted (s : Summaries) (eq : rs.toList = flatten s) (sol : Solution rs bits) :
    extract bits s = groups s (Possible s) := assembled s (0,[]) (at_start s eq sol)

theorem fallback (s : Summaries) :
    supported s = if (flatten s).isEmpty then [] else groups s (Possible s) := by
  have h := built s
  have emp : (network s).keys.isEmpty = (flatten s).isEmpty := by
    cases xs : flatten s <;> simp [h.keys,xs]
  have size : (network s).keys.size = (flatten s).toArray.size := by simp [h.keys]
  unfold supported
  dsimp only
  rw [emp,size,extracted s (by simp) (propagates h)]

end ViveProofs.Inputs
