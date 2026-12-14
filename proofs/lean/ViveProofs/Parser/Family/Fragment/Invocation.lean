-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Invocation

/-! Relate each normalized call and each consumed continuation
    to the physical row at the same ordinal. -/
namespace ViveProofs.Parser.Family.Fragment
open Vive.Surface.Frame (ExpandedRow Replacement RowOrigin RowRole ArgumentRows)
open Vive.Surface.Frame.FamilyFragment (invokes)
open Vive.Surface.Frame.FamilyFragment.Invocation

inductive Adapted (r : ExpandedRow) : ExpandedRow → List Replacement → Prop
  | same : Adapted r r []
  | joined (n : Nat) (tail : Tail) :
      Adapted r (replaceTail r n tail) [⟨(r.text.take n).length, r.text.length-(r.text.take n).length,tail.text.length⟩]
  | consumed : Adapted r (consumed r) [⟨0,r.text.length,0⟩]

theorem Adapted.origin (h : Adapted r s edits) :
    s.origin.file = r.origin.file ∧ s.origin.number = r.origin.number ∧ s.origin.changes = edits ++ r.origin.changes := by
  cases h <;> simp [replaceTail,Vive.Surface.Frame.FamilyFragment.Invocation.consumed,ExpandedRow.replace]

theorem Adapted.fragment (h : Adapted r s edits) : s.origin.fragment = r.origin.fragment := by
  cases h <;> rfl

/-- Later edits map a generated token back into the joined invocation.
    An authored argument position then takes precedence over the header. -/
theorem joined_site (r : RowOrigin) (args : ArgumentRows) (join : Replacement)
    (later prior : List Replacement) (col offset : Nat) (site : Nat × Nat)
    (marker : r.role = .joined args) (trail : r.changes = later ++ join :: prior)
    (length : args.prior = prior.length)
    (undo : later.foldl (fun pos edit => edit.original pos) (col-1) = offset)
    (inside : join.start ≤ offset ∧ offset < join.start + join.inserted)
    (loc : args.locate? (offset - join.start) = some site) :
    r.tokenSite col = site := by
  simp [RowOrigin.tokenSite,marker,RowRole.arguments?,trail,length,undo,inside,loc,guard]

private theorem found (r : ExpandedRow) more : ∃ edits, Adapted r (joined r more) edits := by
  unfold joined
  split
  · exact ⟨_,.same⟩
  · exact ⟨_,.joined _ _⟩

inductive Aligned (mask : Nat → Bool) : Nat → Nat → List ExpandedRow → List ExpandedRow → Prop
  | empty : Aligned mask n skip [] []
  | step (one : Adapted x y edits) (kept : mask n → invokes y → x = y)
      (resume : (skip = 0 ∨ x.origin.role.isHead) → ¬invokes x → x = y ∧ next = 0)
      (tail : Aligned mask (n+1) next rs ss) : Aligned mask n skip (x::rs) (y::ss)

private theorem unchanged : Aligned mask n 0 rs rs := by
  induction rs generalizing n with
  | nil => exact .empty
  | cons _ _ ih => exact .step .same (fun _ _ => rfl) (fun _ _ => ⟨rfl,rfl⟩) ih

private theorem folded (rows) (mask : Nat → Bool) (skip : Nat) (out : Array ExpandedRow) :
    ∃ result, (gather path mask rows skip out).toList = out.toList ++ result ∧ Aligned mask (out.size+1) skip rows result := by
  induction rows generalizing skip out with
  | nil => exact ⟨[],by simp [gather],.empty⟩
  | cons r rs ih =>
    have push {s edits} (ok : Adapted r s edits) (kept : mask (out.size+1) → invokes s → r = s) (n)
        (reset : (skip = 0 ∨ r.origin.role.isHead) → ¬invokes r → r = s ∧ n = 0) :
        ∃ xs, (gather path mask rs n (out.push s)).toList = out.toList ++ xs ∧ Aligned mask (out.size+1) skip (r::rs) xs := by
      obtain ⟨tail,eq,rel⟩ := ih n (out.push s)
      exact ⟨s::tail,by simpa using eq,.step ok kept reset (by simpa using rel)⟩
    rw [gather]
    split
    next held =>
      apply push .consumed _ _ (by simp_all)
      intro _ bad
      exact ((by decide : ¬Vive.Surface.Frame.FamilyDirective.invokes "".toSubstring) (Bool.and_eq_true_iff.mp bad).2).elim
    split
    next visible =>
      obtain ⟨es,h⟩ := found r (following path rs (Vive.Source.Rows.nesting r.text.toSubstring 0))
      exact push h (by simp_all) _ (by simp_all)
    · exact push .same (fun _ _ => rfl) _ (fun _ _ => ⟨rfl,rfl⟩)

theorem adapted_rows (rows : List ExpandedRow) (mask : Nat → Bool) :
    Aligned mask 1 0 rows (grouped path rows mask) := by
  unfold grouped
  split
  · obtain ⟨_,eq,h⟩ := folded rows mask 0 #[]
    rw [eq]; exact h
  · exact unchanged

theorem grouped_idle (h : ∀ r ∈ rows, ¬ invokes r) : grouped path rows mask = rows := by
  unfold grouped
  split
  next yes =>
    obtain ⟨r,mem,ok⟩ := List.any_eq_true.mp yes
    exact (h r mem (Bool.and_eq_true_iff.mp ok).1).elim
  · rfl

theorem Aligned.member {i : Nat} (h : Aligned mask n skip xs ys) (hit : ys[i]? = some y) :
    ∃ x edits, xs[i]? = some x ∧ Adapted x y edits ∧ (mask (n+i) → invokes y → x = y) := by
  induction h generalizing i with
  | empty => simp at hit
  | step change kept _ tail ih =>
    cases i with
    | zero => cases Option.some.inj hit; exact ⟨_,_,rfl,change,kept⟩
    | succ i => simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,List.getElem?_cons_succ] using ih hit

end ViveProofs.Parser.Family.Fragment
