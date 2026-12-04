-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Series
import ViveProofs.Parser.Family.Pass.Refusal

/-! The second pass handles its source rows in order. Successful
    execution appends exactly the ordered leaves of the series.
    Failure retains the completed root calls preceding its site. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment
open Collection (Mask)

private theorem drop_at {src : Array ExpandedRow} (live : pos < src.size) :
    src.toList.drop pos = src[pos] :: src.toList.drop (pos+1) := by
  simpa using (List.drop_eq_getElem_cons (l:=src.toList) live)

private theorem extend_cons (b) (t) (ts) : extend b (t::ts) = extend (extend b [t]) ts :=
  extend_append (xs:=[t])

theorem walk_iff (ok : Mask hidden_ mask) :
    walk path fs src hidden_ pos s = .ok b ↔
    ∃ ts, Series path fs mask (pos+1) (src.toList.drop pos) ts ∧ b = extend s ts := by
  rw [walk]
  split
  next live =>
    rw [drop_at live]
    constructor
    · intro read
      obtain ⟨m,one,rest⟩ := bind_ok read
      obtain ⟨t,head,rfl⟩ := (visit_iff (ok _)).mp one
      obtain ⟨ts,tail,eq⟩ := (walk_iff ok).mp rest
      exact ⟨_,.next head tail,by rw [extend_cons]; exact eq⟩
    · rintro ⟨_,roots,eq⟩
      cases roots with
      | next a tail =>
        rw [(visit_iff (out:=s) (ok _)).mpr ⟨_,a,rfl⟩]
        rw [extend_cons] at eq
        exact (walk_iff ok).mpr ⟨_,tail,eq⟩
  next stop =>
    rw [List.drop_eq_nil_of_le (show src.toList.length ≤ pos from Nat.le_of_not_gt stop)]
    constructor
    · intro h; cases h; exact ⟨[],.nil,by simp⟩
    · rintro ⟨_,roots,rfl⟩; cases roots; rw [extend_empty]; rfl
termination_by src.size-pos

theorem failure_iff (ok : Mask hidden_ mask) :
    walk path fs src hidden_ pos s = .error msg ↔ Failure path fs mask (pos+1) (src.toList.drop pos) msg := by
  rw [walk]
  split
  next live =>
    have more (b : Batch) := failure_iff (path:=path) (fs:=fs) (src:=src) (pos:=pos+1) (s:=b) (msg:=msg) ok
    rw [drop_at live]
    constructor
    · intro bad
      rcases Pass.bind_failed.mp bad with first|⟨b,one,rest⟩
      · exact .first ((problem_iff (ok _)).mp first)
      · obtain ⟨_,root,_⟩ := (visit_iff (ok _)).mp one
        exact .later root ((more _).mp rest)
    · intro bad
      cases bad with
      | first h => rw [(problem_iff (out:=s) (ok _)).mpr h]; rfl
      | later root rest =>
        rw [(visit_iff (out:=s) (ok _)).mpr ⟨_,root,rfl⟩]
        exact (more _).mpr rest
  next stop =>
    rw [List.drop_eq_nil_of_le (show src.toList.length ≤ pos from Nat.le_of_not_gt stop)]
    constructor <;> intro bad <;> cases bad
termination_by src.size-pos

end Fragment

end ViveProofs.Parser.Family
