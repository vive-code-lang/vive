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

private theorem plainColon (xs : List Char) : (∀ c ∈ xs, (c != ':') = true) ↔ ':' ∉ xs := by
  simp only [bne_iff_ne]
  exact ⟨fun h mem => h _ mem rfl,fun h _ mem eq => h (eq ▸ mem)⟩

theorem spelling_none (s : String) : Vive.Source.annotation? s = none ↔ ':' ∉ s.toList := by
  simp only [Vive.Source.annotation?,beq_iff_eq,(Suffix.start s).scan_all,plainColon]
  split <;> simp_all

private theorem spelling (s : String) (field kind : List Char)
    (shape : s.toList = field ++ ':' :: kind) (clean : ':' ∉ field) :
    Vive.Source.annotation? s = some (String.mk field,String.mk kind) := by
  have start : Suffix s 0 (field ++ ':' :: kind) := by rw [←shape];exact Suffix.start s
  have mark := start.advance
  have allowed : ∀ c ∈ field, (c != ':') = true := (plainColon _).mpr clean
  have cut : Vive.Text.scan s (· != ':') = 0 + width field := by
    rw [start.scan,List.takeWhile_append_of_pos allowed];simp
  have rest : Suffix s (0+width field+1) (kind++[]) := by simpa using mark.tail
  have end_ : s.endPos = ⟨0+width field+1+width kind⟩ := by
    unfold String.endPos;rw [rest.size,List.append_nil]
  unfold Vive.Source.annotation?
  simp only [cut,beq_iff_eq,if_neg (Nat.ne_of_lt mark.inside),end_]
  exact congrArg some (Prod.ext start.extract rest.extract)

theorem spelling_some {s raw kind : String} :
    Vive.Source.annotation? s = some (raw,kind) ↔ s.toList = raw.toList ++ ':' :: kind.toList ∧ ':' ∉ raw.toList := by
  refine ⟨?_,fun h => spelling s _ _ h.1 h.2⟩
  intro hit
  let p := fun c => c != ':'
  let first := s.toList.takeWhile p
  have src : s.toList = first ++ s.toList.dropWhile p := List.takeWhile_append_dropWhile.symm
  have cut : CoreSyntax.Cut p s.toList first (s.toList.dropWhile p) :=
    cut_iff.mp (span_eq _ _)
  have clean : ':' ∉ first := (plainColon _).mp cut.items
  cases rest : s.toList.dropWhile p with
  | nil =>
    rw [rest,List.append_nil] at src
    rw [(spelling_none s).mpr (by rw [src];exact clean)] at hit
    cases hit
  | cons c tail =>
    have eq : c = ':' := by simpa [p] using cut.stop c tail rest
    rw [rest,eq] at src
    rw [spelling s first tail src clean] at hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    exact ⟨src,clean⟩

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

end ViveProofs.CoreSyntax.Header
