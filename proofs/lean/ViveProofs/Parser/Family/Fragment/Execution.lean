-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Total

/-! The explicit stack implements the recursive forest. Completing
    a prefix appends its leaves and resumes the untouched suffix.
    A refusal interrupts execution before any later stack item. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

private theorem drain_empty : drain path fs [] out = .ok out := by rw [drain]; rfl

private theorem skip (copy : ¬Invokes r) :
    drain path fs ((r,a)::tail) out = drain path fs tail (out.push r) := by
  rw [drain,if_neg (mt invokes_iff.mp copy)]

private theorem nest (ok : Ready path fs r a u kids) :
    drain path fs ((r,a)::tail) out = drain path fs (under (a.enter r u) kids ++ tail) out := by
  rw [drain,if_pos (invokes_iff.mpr ok.1),resolve_iff.mpr ok.2.1]
  simp only [bind,Except.bind,suppliedRows_iff.mpr ⟨kids,ok.2.2,rfl⟩]

private theorem fault (h : Fault path fs r a msg) : drain path fs ((r,a)::tail) out = .error msg := by
  cases h with
  | request inv bad => rw [drain,if_pos (invokes_iff.mpr inv),refused_iff.mpr bad]; rfl
  | render inv picked bad =>
    rw [drain,if_pos (invokes_iff.mpr inv),resolve_iff.mpr picked]
    simp only [bind,Except.bind,suppliedFailed_iff.mpr bad]

theorem Forest.resume (h : Forest path fs ps ts) (tail : List Pending) (out : Array ExpandedRow) :
    drain path fs (ps++tail) out = drain path fs tail (out ++ (leaves ts).toArray) := by
  induction h generalizing tail out with
  | empty => simp [leaves]
  | leaf plain _ ih =>
    rw [List.cons_append,skip plain,ih,leaves]
    congr 1
    apply Array.toList_inj.mp
    simp
  | branch ok _ _ left right =>
    rw [List.cons_append,nest ok,left,right,leaves]
    congr 1
    apply Array.toList_inj.mp
    simp

theorem Rejected.interrupt (h : Rejected path fs ps msg) (tail : List Pending) (out : Array ExpandedRow) :
    drain path fs (ps++tail) out = .error msg := by
  induction h generalizing tail out with
  | first bad => exact fault bad
  | child ready _ ih => rw [List.cons_append,nest ready,ih]
  | @later x t xs _ one _ ih =>
    change drain path fs ([x] ++ (xs++tail)) out = _
    rw [one.resume,ih]

theorem Forest.run (h : Forest path fs ps ts) : drain path fs ps out = .ok (out ++ (leaves ts).toArray) := by
  have k := h.resume [] out
  rwa [List.append_nil,drain_empty] at k

theorem Rejected.run (h : Rejected path fs ps msg) : drain path fs ps out = .error msg := by
  simpa using h.interrupt [] out

theorem drain_iff : drain path fs ps out = .ok rows ↔
    ∃ ts, Forest path fs ps ts ∧ rows.toList = out.toList ++ leaves ts := by
  constructor
  · intro ok
    rcases outcome path fs ps with ⟨ts,h⟩|⟨e,bad⟩
    · rw [h.run] at ok
      cases ok
      exact ⟨ts,h,by simp⟩
    · rw [bad.run] at ok; contradiction
  · rintro ⟨ts,h,eq⟩
    rw [h.run]
    apply congrArg Except.ok
    apply Array.toList_inj.mp
    simpa using eq.symm

theorem rejected_iff : drain path fs ps out = .error msg ↔ Rejected path fs ps msg := by
  constructor
  · intro bad
    rcases outcome path fs ps with ⟨ts,h⟩|⟨e,issue⟩
    · rw [h.run] at bad; contradiction
    · rw [issue.run] at bad; cases bad; exact issue
  · exact Rejected.run

end Fragment

end ViveProofs.Parser.Family
