-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.CapturedHeader
import ViveProofs.CoreSyntax.Resolved.Vacancy

/-! Nominal substitution applies to real type annotations in
    records and procedure slots. A procedure's vacancy marker
    survives through the linked worker's published result lists. -/
namespace ViveProofs.CoreSyntax.Vacancy
open Vive.Surface.Frame (TypeNames)
open Header (Name)
open Resolved (ResultToken)
open Vive.Source (Exit Signature Procedure)

private theorem replaces (n : Name key) (t : ResultToken raw key (some ty)) (r : String → String) :
    TypeNames.mapSlot r raw = key ++ ":" ++ r ty := by
  obtain ⟨shape,clean,_⟩ := Text.Delimited.two.mp t
  have head : raw.takeWhile (· != ':') = key := by
    rw [Text.takeWhile,←t.initial]; rfl
  have distinct : key ≠ raw := by intro same; rw [same,shape] at clean; simp at clean
  have tail : raw.drop (key.length + 1) = ty := by
    apply String.ext
    rw [Text.drop_eq]
    change raw.toList.drop (key.toList.length + 1) = ty.toList
    rw [shape,List.drop_append]; rfl
  simp only [TypeNames.mapSlot,Text.front_iff _ '@' (by decide),←Protocol.marker,(n.unmarked shape).1,
    head,beq_iff_eq,distinct,tail,Bool.false_eq_true,if_false]
  split
  · rename_i same
    rw [same,String.append_assoc]
    exact String.ext shape
  · rfl

theorem storage_type (n : Name key) (t : ResultToken raw key (some ty)) (names : TypeNames) :
    names.slot raw = key ++ ":" ++ names.slotType ty :=
  replaces n t _

theorem parameter_type (n : Name key) (t : ResultToken raw key (some ty)) (use_ : ty ≠ "vacant") (names : TypeNames) :
    names.procedureSlot raw = key ++ ":" ++ names.slotType ty := by
  unfold TypeNames.procedureSlot
  rw [replaces n t]
  simp [use_]

theorem unchanged (n : Name key) (types : TypeNames) : types.procedureSlot (token key) = token key := by
  unfold TypeNames.procedureSlot
  rw [replaces n (spelling n)]
  simp [token,String.append_assoc]

def Repeats (before after_ : Exit) := ∀ key, Declared before key → Declared after_ key

def Paired (a b : Signature) := Repeats a.ok b.ok ∧ Repeats a.err b.err

theorem Paired.refl (s : Signature) : Paired s s := ⟨fun _ h => h,fun _ h => h⟩

private theorem renames (types : TypeNames) (e : Exit) : Repeats e {e with fields := e.fields.map types.procedureSlot} :=
  fun _ h => ⟨h.1,List.mem_map.mpr ⟨_,h.2,unchanged h.1 _⟩⟩

theorem retyped (names : TypeNames) (p : Procedure) : Paired p.frame (File.retyped names p) := by
  unfold File.retyped
  split
  · exact .refl _
  · exact ⟨renames _ _,renames _ _⟩

private theorem repeated (e : Schemas.Groups.Individual x y) : Repeats x y := by
  rintro key ⟨n,where_⟩
  have off : ¬Schemas.marked '%' (token key) := fun m => Bool.eq_false_iff.mp (plain n).2 (Schemas.marked_iff.mpr m)
  exact ⟨n,e _ where_ off⟩

theorem prepared (ready : Schemas.Groups.Prepared ms file a b) : Paired a b :=
  ⟨repeated ready.individuals.yes,repeated ready.individuals.no⟩

def Exits (s : Signature) (p : Vive.Core.Proc) :=
  (∀ n, Declared s.ok n → n ∉ p.yes) ∧ (∀ n, Declared s.err n → n ∉ p.no)

theorem Exits.before (h : Exits s p) (keep : Paired raw s) : Exits raw p :=
  ⟨fun n m => h.1 n (keep.1 n m),fun n m => h.2 n (keep.2 n m)⟩

theorem worker (w : Linked.AuthoredWorker ms v m d p) : Exits w.original.frame p := by
  obtain ⟨_,_,_,yes,no,_⟩ := w.typed.signature
  have now : Exits w.source.frame p := ⟨fun _ => omitted yes,fun _ => omitted no⟩
  exact now.before (prepared w.prepared)

theorem captured (w : Linked.AuthoredWorker ms v m d p) (input : Diagnostics.Captured.Textual files path text)
    (read : files.moduleAt path text = .ok m) (mem : d ∈ m.declarations.toList) (kind : Linked.Physical d.header.words) :
    ∃ raw : Linked.CapturedHeader text path d.header.number w.original.frame, Exits raw.procedure.frame p := by
  obtain ⟨raw⟩ := Linked.captured_header input read mem kind w.opening
  have same := worker w
  rw [raw.scope] at same
  exact ⟨raw,same.before (retyped ..)⟩

end ViveProofs.CoreSyntax.Vacancy
