-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Assembly.Rows
import ViveProofs.CoreSyntax.Physical.Assembly.Body

/-! The row boundaries in an authored assembly block partition its
    body into a nonempty sequence of target sections. -/
namespace ViveProofs.CoreSyntax.Ebnf.Assembly
open Grammar.Rule (ref)
open Vive.Core (Line)
open Physical.Assembly (Section Body)

def Members (g : Grammar.Rules) (ms : List Line) :=
  ∀ ln ∈ ms, Accepts g (ref "assembly-member") ln.words

def Group (g : Grammar.Rules) (src : List Line) :=
  ∃ hd rest target, src = hd::rest ∧ hd.words = "target"::target ∧
    Accepts g (ref "assembly-target") target ∧ Members g rest

theorem Group.add (h : Group g src) (line : Accepts g (ref "assembly-member") (ln : Line).words) :
    Group g (src ++ [ln]) := by
  obtain ⟨_,rest,_,rfl,head,ready,members⟩ := h
  refine ⟨_,_,_,rfl,head,ready,?_⟩
  intro x mem
  rcases List.mem_append.mp mem with prior | fresh
  · exact members _ prior
  · exact List.mem_singleton.mp fresh ▸ line

theorem Rules.group (r : Rules g) (s : Section src v) : Group g src := by
  induction s with
  | target tag parsed =>
    exact ⟨_,_,_,rfl,tag,r.target_iff.mpr ⟨_,_,_,rfl,parsed⟩,by simp [Members]⟩
  | clobber _ tag valid ih => exact ih.add (r.member_iff.mpr (.inl ⟨_,tag,valid⟩))
  | inputs _ tag role valid ih => exact ih.add (r.member_iff.mpr (.inr (.inl ⟨_,_,_,_,tag,role,valid⟩)))
  | instruction _ tag ih => exact ih.add (r.member_iff.mpr (.inr (.inr ⟨_,tag⟩)))

private theorem extend (r : Rules g) (s : Section prev v) (ms : Members g tail) :
    ∃ u, Section (prev ++ tail) u := by
  induction tail generalizing prev v with
  | nil => exact ⟨v,by simpa using s⟩
  | cons ln more ih =>
    have rest : Members g more := fun x m => ms x (.tail _ m)
    rcases r.member_iff.mp (ms ln (.head _)) with ⟨_,reg,valid⟩ | ⟨_,_,_,_,inputs,role,valid⟩ | ⟨_,inst⟩
    · simpa using ih (.clobber s reg valid) rest
    · simpa using ih (.inputs s inputs role valid) rest
    · simpa using ih (.instruction s inst) rest

theorem Rules.group_iff (r : Rules g) : Group g src ↔ ∃ v, Section src v := by
  constructor
  · rintro ⟨hd,rest,_,rfl,head,ready,members⟩
    obtain ⟨_,_,_,rfl,parsed⟩ := r.target_iff.mp ready
    exact extend r (.target head parsed) members
  · exact fun ⟨_,s⟩ => r.group s

inductive Groups (g : Grammar.Rules) : List Line → Prop
  | one (head : Group g src) : Groups g src
  | next (head : Group g src) (tail : Groups g more) : Groups g (src ++ more)

theorem Rules.groups_iff (r : Rules g) : Groups g src ↔ ∃ vs, vs ≠ [] ∧ Body src vs := by
  constructor
  · intro ready
    induction ready with
    | one head =>
      obtain ⟨v,s⟩ := r.group_iff.mp head
      exact ⟨[v],by simp,by simpa using Body.next s .empty⟩
    | next head _ ih =>
      obtain ⟨v,s⟩ := r.group_iff.mp head
      obtain ⟨vs,_,tail⟩ := ih
      exact ⟨v::vs,by simp,.next s tail⟩
  · rintro ⟨vs,ne,body⟩
    induction body with
    | empty => contradiction
    | next head tail ih =>
      cases tail with
      | empty => simpa using Groups.one (r.group head)
      | next _ _ => exact .next (r.group head) (ih (by simp))

end ViveProofs.CoreSyntax.Ebnf.Assembly
