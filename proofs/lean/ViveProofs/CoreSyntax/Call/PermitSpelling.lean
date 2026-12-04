-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Call.Limit
import ViveProofs.Text.Fields

/-! The printer writes a numeric operand index even when the author
    used a name. Every accepted policy round-trips under any ordered
    operand list, preserving its exact sequence and projections. -/
namespace ViveProofs.CoreSyntax.Call.Permissions
open Vive.Core.Effects (Permit parsePermit parseLimit callSpelling)
open Grammar.Lexical (Subsequent)
open Text (Delimited)

def Valid (p : Permit) :=
  ∃ labels, Delimited '.' p.effect.toList labels ∧ (∀ n ∈ labels, Segment n) ∧ ∀ n ∈ p.fields, Segment n

theorem Member.valid (m : Member names raw p) : Valid p := by
  obtain ⟨_,⟨_,labels,_,d,_,a,b⟩,_⟩ := m
  exact ⟨labels,d,a,b⟩

theorem Limits.valid (h : Limits names raw ps) : ∀ p ∈ ps, Valid p := by
  obtain ⟨_,_,body⟩ := h
  cases body with
  | empty => simp
  | items _ _ e =>
    intro p mem
    obtain ⟨_,_,x⟩ := e.right mem
    exact x.valid

private def parts (p : Permit) := toString p.slot :: p.fields

private def path (p : Permit) := String.intercalate "." (parts p)

private theorem Valid.clean (m : Valid p) (other : ¬Subsequent c false) :
    ∀ s ∈ parts p, c ∉ s.toList := by
  obtain ⟨_,_,_,fields⟩ := m
  refine List.forall_mem_cons.mpr ⟨?_,fun x h => (fields x h).excludes other⟩
  exact fun h => other (.inr (.inl ((Text.Fields.natural _).digits _ h)))

private theorem Valid.path (m : Valid p) : Delimited '.' (path p).toList (parts p) :=
  .separate (by simp [parts]) (m.clean (by unfold Subsequent Grammar.Lexical.Initial; decide))

private theorem Valid.avoids (m : Valid p) (other : ¬Subsequent c false) (dot : c ≠ '.') :
    c ∉ p.effect.toList ∧ c ∉ (Permissions.path p).toList := by
  have second := m.path.excludes dot (m.clean other)
  obtain ⟨_,d,labels,_⟩ := m
  exact ⟨d.excludes dot (fun x h => (labels x h).excludes other),second⟩

private theorem Valid.spelled (m : Valid p) : Delimited '@' p.spelling.toList [p.effect,Permissions.path p] :=
  Delimited.two.mpr ⟨by simp [Permit.spelling,Permissions.path,parts,String.toList],m.avoids (by unfold Subsequent Grammar.Lexical.Initial; decide) (by decide)⟩

theorem Valid.member (m : Valid p) : Member names p.spelling p := by
  obtain ⟨labels,d,hs,fs⟩ := m
  have h : Valid p := ⟨labels,d,hs,fs⟩
  exact ⟨_,⟨_,labels,h.spelled,d,h.path,hs,fs⟩,.inl (Text.Fields.natural _)⟩

theorem permit_spelling (names : List String) : parsePermit names p.spelling = .ok p ↔ Valid p :=
  permit_iff.trans ⟨Member.valid,Valid.member⟩

private theorem Valid.comma (h : Valid p) : ',' ∉ p.spelling.toList := by
  obtain ⟨a,b⟩ := h.avoids (c := ',') (by unfold Subsequent Grammar.Lexical.Initial; decide) (by decide)
  exact h.spelled.excludes (by decide) (by simpa using And.intro a b)

private theorem spelled_each (v : ∀ p ∈ ps, Valid p) : Types.Each (Member names) (ps.map Permit.spelling) ps := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨h,all⟩ := List.forall_mem_cons.mp v
    exact .cons h.member (ih all)

theorem printed (v : ∀ p ∈ ps, Valid p) : Limits names (callSpelling ps) ps := by
  let text := String.intercalate "," (ps.map Permit.spelling)
  refine ⟨text,by simp [enclosed,callSpelling,text,String.toList],?_⟩
  cases ps with
  | nil => exact .empty
  | cons p ps =>
    have split_ : Delimited ',' text.toList ((p :: ps).map Permit.spelling) := by
      apply Delimited.separate (by simp)
      rintro x mem
      obtain ⟨r,m,rfl⟩ := List.mem_map.mp mem
      exact (v r m).comma
    refine .items ?_ split_ (spelled_each v)
    intro e
    have same := split_.initial
    rw [e] at same
    have isempty : p.spelling.toList = [] := congrArg String.toList same
    simp [Permit.spelling,String.toList] at isempty

theorem call_spelling (names : List String) : parseLimit (callSpelling ps) names = .ok ps ↔ ∀ p ∈ ps, Valid p :=
  limit_iff.trans ⟨Limits.valid,printed⟩

theorem reparse (ok : parseLimit op args = .ok ps) (actuals : List String) :
    parseLimit (callSpelling ps) actuals = .ok ps :=
  (call_spelling _).mpr (limit_iff.mp ok).valid

end ViveProofs.CoreSyntax.Call.Permissions
