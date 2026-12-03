-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Split

/-!
# Physical parameter declarations

A bare name denotes a vacant place with an inferred type. A declared
type makes the place live unless the name ends in a question mark or
the declaration says vacant. Group references and capability markers
are retained for later expansion. This is a grammar for the initial
header reader, before its type, group and grant names are resolved.
-/

namespace ViveProofs.CoreSyntax.Header
open Vive.Source
open Grammar.Lexical (Initial Subsequent)
open ViveProofs.Text

def typed (name type : String) (vacant byValue : Bool) : Field :=
  if type = "vacant" then .slot ⟨name,none,false,byValue,none⟩
  else .slot ⟨name,some type,!vacant,byValue,none⟩

/-- The complete spelling of one field, including its category and role. -/
inductive EntryItem (token : String) : Bool → Field → Prop where
  | capability (src : token.toList = '@' :: cs) : EntryItem token false (.capability token)
  | group (src : token.toList = '%' :: cs) : EntryItem token false (.group token)
  | bare (valid : Name token) : EntryItem token value (.slot ⟨token,none,false,value,none⟩)
  | typed (src : token.toList = name.toList ++ vacancy vacant ++ ':' :: ty.toList)
      (valid : Name name) (content : ty.toList ≠ []) (clean : ':' ∉ ty.toList) :
      EntryItem token value (Header.typed name ty vacant value)

private theorem start (s : String) (c : Char) :
    s.startsWith (String.singleton c) ↔ ∃ rest, s.toList = c :: rest := startsWith_iff s _

private theorem filled (s : String) : s.isEmpty = false ↔ s.toList ≠ [] := by
  simp only [Bool.eq_false_iff, String.isEmpty, ne_eq, beq_iff_eq]
  constructor
  · intro ne empty
    apply ne
    change (⟨width s.toList⟩ : String.Pos) = 0
    rw [empty]; rfl
  · intro ne eq
    have pos := width_pos ne
    have zero : width s.toList = 0 := String.Pos.mk.inj eq
    omega

private theorem noMark {token : String} (known : Name name)
    (src : token.toList = name.toList ++ after) (bad : ¬ Initial c) :
    token.startsWith (String.singleton c) = false := by
  apply Bool.eq_false_iff.mpr
  intro badMark
  obtain ⟨rest,mark⟩ := (start token c).mp badMark
  obtain ⟨a,_,eq,init⟩ := known.first
  rw [src,eq,List.cons_append] at mark
  exact bad ((List.cons.inj mark).1 ▸ init)

private theorem marks {token : String} (known : Name name) (src : token.toList = name.toList ++ after) :
    token.startsWith "@" = false ∧ token.startsWith "%" = false :=
  ⟨noMark (c := '@') known src (by unfold Initial; decide),
   noMark (c := '%') known src (by unfold Initial; decide)⟩

private theorem bare (cap : (!byValue && token.startsWith "@") = false)
    (grp : (!byValue && token.startsWith "%") = false) (shape : token.splitOn ":" = [n]) :
    Signature.field token byValue = .ok out ↔ Name n ∧ Field.slot ⟨n,none,false,byValue,none⟩ = out := by
  simp [Signature.field, cap, grp, shape, bind_iff, identifier_iff, pure, Except.pure, and_assoc]

private theorem declared (cap : (!byValue && token.startsWith "@") = false)
    (grp : (!byValue && token.startsWith "%") = false) (shape : token.splitOn ":" = [raw,ty]) :
    Signature.field token byValue = .ok out ↔
      ∃ name vacant, SlotName raw name vacant ∧ ty.isEmpty = false ∧ typed name ty vacant byValue = out := by
  by_cases no : ty = "vacant"
  · subst ty
    simp [Signature.field, cap, grp, shape, bind_iff, typed, storageSlotName_iff,
      show "vacant".isEmpty = false from rfl, pure, Except.pure]
  · cases empty : ty.isEmpty <;>
      simp [Signature.field, cap, grp, shape, empty, no, bind_iff, typed, storageSlotName_iff,
        pure, Except.pure, throw]

private theorem EntryItem.read (h : EntryItem token byValue out) : Signature.field token byValue = .ok out := by
  cases h with
  | capability src =>
    have mark : token.startsWith "@" := (start token '@').mpr ⟨_,src⟩
    simp [Signature.field, mark, pure, Except.pure]
  | group src =>
    have cap : token.startsWith "@" = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨_,eq⟩ := (start token '@').mp hit
      rw [src] at eq
      cases eq
    have mark : token.startsWith "%" := (start token '%').mpr ⟨_,src⟩
    simp [Signature.field, cap, mark, pure, Except.pure, bind, Except.bind]
  | bare known =>
    obtain ⟨cap,group⟩ := marks (token := token) (after := []) known (by simp)
    have parts : token.splitOn ":" = [token] := (splitOn_one token ':').mpr
      ⟨rfl,known.excludes (by unfold Subsequent Initial; decide)⟩
    exact (Header.bare (by simp [cap]) (by simp [group]) parts).mpr ⟨known,rfl⟩
  | @typed vacant name _ ty src known full clean =>
    let raw := String.mk (name.toList ++ vacancy vacant)
    obtain ⟨cap,group⟩ := marks known (src.trans (List.append_assoc ..))
    have notColon := known.excludes (c := ':') (by unfold Subsequent Initial; decide)
    have no : ':' ∉ raw.toList := by
      change ':' ∉ name.toList ++ vacancy vacant
      rw [List.mem_append,not_or]
      exact ⟨notColon,by cases vacant <;> decide⟩
    have parts : token.splitOn ":" = [raw,ty] := (splitOn_two token ':').mpr ⟨src,no,clean⟩
    exact (declared (by simp [cap]) (by simp [group]) parts).mpr
      ⟨name,vacant,⟨known,rfl⟩,(filled ty).mpr full,rfl⟩

theorem field_iff : Signature.field token byValue = .ok out ↔ EntryItem token byValue out := by
  refine ⟨?_, EntryItem.read⟩
  intro read
  cases cap : !byValue && token.startsWith "@"
  next =>
    cases grp : !byValue && token.startsWith "%"
    next =>
      match parts : token.splitOn ":" with
      | [] | _::_::_::_ => simp [Signature.field, cap, grp, parts, throw] at read
      | [name] =>
        obtain ⟨rfl,_⟩ := (splitOn_one token ':').mp parts
        obtain ⟨valid,rfl⟩ := (bare cap grp parts).mp read
        exact .bare valid
      | [raw,ty] =>
        obtain ⟨src,_,clean⟩ := (splitOn_two token ':').mp parts
        obtain ⟨name,vacant,⟨valid,shown⟩,nonempty,rfl⟩ := (declared cap grp parts).mp read
        rw [shown] at src
        exact .typed src valid ((filled ty).mp nonempty) clean
    next =>
      simp [Signature.field, cap, grp, pure, Except.pure, bind, Except.bind] at read
      subst out
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at grp
      obtain ⟨_,src⟩ := (start token '%').mp grp.2
      rw [grp.1]
      exact .group src
  next =>
    simp [Signature.field, cap, pure, Except.pure] at read
    subst out
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at cap
    obtain ⟨_,src⟩ := (start token '@').mp cap.2
    rw [cap.1]
    exact .capability src

end ViveProofs.CoreSyntax.Header
