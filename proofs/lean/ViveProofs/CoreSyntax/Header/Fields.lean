-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Split
import ViveProofs.Text.Scan
import ViveProofs.CoreSyntax.Delimiter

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

def typed (name type : String) (vacant : Bool) (mode : SlotMode) : Field :=
  if type = "vacant" then .slot ⟨name,none,false,mode,none⟩
  else .slot ⟨name,some type,!vacant,mode,none⟩

/-- The complete spelling of one field, including its category and role. -/
inductive EntryItem (token : String) : SlotMode → Field → Prop where
  | capability (src : token.toList = '@' :: cs) : EntryItem token .place (.capability token)
  | group (src : token.toList = '%' :: cs) : EntryItem token .place (.group token)
  | bare (valid : Name token) : EntryItem token value (.slot ⟨token,none,false,value,none⟩)
  | typed (src : token.toList = name.toList ++ vacancy vacant ++ ':' :: ty.toList)
      (valid : Name name) (content : ty.toList ≠ []) :
      EntryItem token value (Header.typed name ty vacant value)

private theorem start (s : String) (c : Char) :
    s.startsWith (String.singleton c) ↔ ∃ rest, s.toList = c :: rest := startsWith_iff s _

private theorem noMark {token : String} (known : Name name)
    (src : token.toList = name.toList ++ after) (bad : ¬ Initial c) :
    token.startsWith (String.singleton c) = false := by
  apply Bool.eq_false_iff.mpr
  intro badMark
  obtain ⟨rest,mark⟩ := (start token c).mp badMark
  obtain ⟨a,_,eq,init⟩ := known.first
  rw [src,eq,List.cons_append] at mark
  exact bad ((List.cons.inj mark).1 ▸ init)

theorem Name.unmarked {token : String} (known : Name name) (src : token.toList = name.toList ++ after) :
    token.startsWith "@" = false ∧ token.startsWith "%" = false :=
  ⟨noMark (c := '@') known src (by unfold Initial; decide),
   noMark (c := '%') known src (by unfold Initial; decide)⟩

theorem spelling_none (s : String) : Vive.Source.annotation? s = none ↔ ':' ∉ s.toList :=
  Text.first_none s ':'

theorem spelling_some {s raw kind : String} :
    Vive.Source.annotation? s = some (raw,kind) ↔ s.toList = raw.toList ++ ':' :: kind.toList ∧ ':' ∉ raw.toList :=
  Text.first_some ':'

private theorem bare (cap : (mode == SlotMode.place && token.startsWith "@") = false)
    (grp : (mode == SlotMode.place && token.startsWith "%") = false) (shape : Vive.Source.annotation? token = none) :
    Signature.field token mode = .ok out ↔ Name token ∧ Field.slot ⟨token,none,false,mode,none⟩ = out := by
  simp [Signature.field, cap, grp, shape, bind_iff, identifier_iff, pure, Except.pure, and_assoc]

private theorem declared (cap : (mode == SlotMode.place && token.startsWith "@") = false)
    (grp : (mode == SlotMode.place && token.startsWith "%") = false) (shape : Vive.Source.annotation? token = some (raw,ty)) :
    Signature.field token mode = .ok out ↔
      ∃ name vacant, SlotName raw name vacant ∧ ty.isEmpty = false ∧ typed name ty vacant mode = out := by
  by_cases no : ty = "vacant"
  · subst ty
    simp [Signature.field, Signature.typed, cap, grp, shape, bind_iff, typed, storageSlotName_iff,
      show "vacant".isEmpty = false from rfl, pure, Except.pure]
  · cases empty : ty.isEmpty <;>
      simp [Signature.field, Signature.typed, cap, grp, shape, empty, no, bind_iff, typed, storageSlotName_iff,
        pure, Except.pure, throw]

private theorem EntryItem.read (h : EntryItem token mode out) : Signature.field token mode = .ok out := by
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
    obtain ⟨cap,group⟩ := Name.unmarked (token := token) (after := []) known (by simp)
    have parts := (spelling_none token).mpr (known.excludes (by unfold Subsequent Initial; decide))
    exact (Header.bare (by simp [cap]) (by simp [group]) parts).mpr ⟨known,rfl⟩
  | @typed vacant name _ ty src known full =>
    let raw := String.mk (name.toList ++ vacancy vacant)
    obtain ⟨cap,group⟩ := Name.unmarked known (src.trans (List.append_assoc ..))
    have notColon := known.excludes (c := ':') (by unfold Subsequent Initial; decide)
    have no : ':' ∉ raw.toList := by
      change ':' ∉ name.toList ++ vacancy vacant
      rw [List.mem_append,not_or]
      exact ⟨notColon,by cases vacant <;> decide⟩
    have parts : Vive.Source.annotation? token = some (raw,ty) := spelling_some.mpr ⟨src,no⟩
    exact (declared (by simp [cap]) (by simp [group]) parts).mpr
      ⟨name,vacant,⟨known,rfl⟩,(filled ty).mpr full,rfl⟩

theorem field_iff : Signature.field token mode = .ok out ↔ EntryItem token mode out := by
  refine ⟨?_, EntryItem.read⟩
  intro read
  cases cap : mode == SlotMode.place && token.startsWith "@"
  next =>
    cases grp : mode == SlotMode.place && token.startsWith "%"
    next =>
      match parts : Vive.Source.annotation? token with
      | none =>
        obtain ⟨valid,rfl⟩ := (bare cap grp parts).mp read
        exact .bare valid
      | some (raw,ty) =>
        obtain ⟨src,_⟩ := spelling_some.mp parts
        obtain ⟨name,vacant,⟨valid,shown⟩,nonempty,rfl⟩ := (declared cap grp parts).mp read
        rw [shown] at src
        exact .typed src valid ((filled ty).mp nonempty)
    next =>
      simp [Signature.field, cap, grp, pure, Except.pure, bind, Except.bind] at read
      subst out
      simp only [Bool.and_eq_true, beq_iff_eq] at grp
      obtain ⟨_,src⟩ := (start token '%').mp grp.2
      rw [grp.1]
      exact .group src
  next =>
    simp [Signature.field, cap, pure, Except.pure] at read
    subst out
    simp only [Bool.and_eq_true, beq_iff_eq] at cap
    obtain ⟨_,src⟩ := (start token '@').mp cap.2
    rw [cap.1]
    exact .capability src

/-- A complete slot field has at most one colon. A header query reads the first two fields. -/
theorem slotField (w : String) (complete : Bool) : slotField? w complete =
    match splitFields w ':' with
    | [] => none
    | name :: args => if complete && !args.tail.isEmpty then none else some (name,args.head?) := by
  obtain ⟨chars⟩ := w
  obtain ⟨fields,parts⟩ := Text.Delimited.total chars ':'
  have eq : splitFields (String.mk chars) ':' = fields := (Text.splitOn_iff _ _).mpr parts
  rw [eq]
  unfold slotField?
  cases parts with
  | last clean => simp [(spelling_none _).mpr clean]
  | @more key typ tail clean more =>
    have ann : annotation? ⟨key ++ ':' :: typ⟩ = some (⟨key⟩,⟨typ⟩) := spelling_some.mpr ⟨rfl,clean⟩
    rw [ann]
    simp only [Vive.Text.before,Text.takeWhile,String.toList,←more.initial]
    cases more with
    | last clean => simp [List.head!]
    | @more val extra rest clean later =>
      have diff : String.mk val ≠ String.mk (val ++ ':' :: extra) := by
        intro e
        rw [String.mk.inj e] at clean
        simp at clean
      match rest with
      | [] => exact (later.nonempty rfl).elim
      | _ :: _ => simp [diff,List.head!]

theorem slotField_iff :
    slotField? token = some (name,kind) ↔ Text.Delimited ':' token.toList (name :: kind.toList) := by
  rw [slotField,←Text.splitOn_iff]
  unfold splitFields
  change _ ↔ token.splitOn ":" = _
  generalize token.splitOn ":" = parts
  match parts with
  | [] | [_] | [_,_] | _::_::_::_ => cases kind <;> simp [Option.toList]

end ViveProofs.CoreSyntax.Header
