-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Join
import ViveProofs.CoreSyntax.Protocol.Profile
import ViveProofs.CoreSyntax.Linked.CapturedHeader

/-! The nominal scope selected by file imports substitutes type
    annotations around a procedure's protocol markers. The state
    following a marker's colon denotes the same protocol state even
    when an imported type has that name. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Field Signature Procedure)
open Vive.Surface.Frame (TypeNames)
open Schemas.Groups (Fields)

theorem mapSlot (resolve : String → String) : Stable (TypeNames.mapSlot resolve) := by
  intro w
  unfold TypeNames.mapSlot
  by_cases has : w.startsWith "@"
  · simp [has]
  simp only [has,Bool.false_eq_true,if_false,false_implies,and_true]
  split
  · rename_i key ty shape
    have h := (Text.splitOn_two w ':').mp shape
    have spelling : w = key ++ ":" ++ ty := by
      apply String.ext
      simpa [String.toList] using h.1
    rw [spelling,leading] at has
    simpa [leading] using has
  · rename_i key ty rest _ shape
    have whole : String.intercalate ":" (w.splitOn ":") = w := Text.split_join w ':'
    rw [shape,Text.intercalate_cons _ _ _ (by simp)] at whole
    rw [←whole,leading] at has
    simpa [leading] using has
  · exact Bool.eq_false_iff.mpr has

theorem slot (types : TypeNames) : Stable types.slot := mapSlot _

theorem procedureSlot (types : TypeNames) : Stable types.procedureSlot := mapSlot _

private theorem args (types : TypeNames) (fs : List Field) :
    identities (fs.map (TypeNames.mapField types.resolve)) = identities fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp_all [identities,TypeNames.mapField]

theorem renamed (types : TypeNames) (authored : Fields s) : SameMarkers s (types.signature s) :=
  .lists (lexical authored) (lexical (Linked.bindings authored types.resolve)) (args types _).symm
    ⟨rfl,((procedureSlot types).map _).symm⟩ ⟨rfl,((procedureSlot types).map _).symm⟩

theorem retyped (types : TypeNames) (p : Procedure) (authored : Fields p.frame) :
    SameMarkers p.frame (File.retyped types p) := by
  unfold File.retyped
  split
  · exact .refl _
  · exact renamed _ authored

theorem declared (types : TypeNames) (sig : d.procedure = some p) (authored : Fields p.frame) :
    ∃ q, (types.declaration d).procedure = some q ∧ SameMarkers p.frame q.frame :=
  ⟨_,File.indexed types sig,retyped types p authored⟩

private theorem map_after (types : TypeNames) (head : List String) (before : String → Bool) :
    signs (head.takeWhile before ++ (head.dropWhile before).map types.procedureSlot) = signs head := by
  have append_ (as bs : List String) : signs (as ++ bs) = signs as ++ signs bs := List.filter_append ..
  rw [append_,(procedureSlot types).map,←append_,List.takeWhile_append_dropWhile]

theorem header (types : TypeNames) (sig : d.procedure = some p) :
    signs (types.declaration d).header.words = signs d.header.words := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,span_eq,pure_bind]
  split
  · rfl
  · exact map_after _ _ _

theorem authored_at (site : File.NamedSite types file rows d) (has : d.procedure = some q) :
    ∃ raw p, d.header.number = raw.header.number ∧ File.Site file rows raw ∧ raw.procedure = some p ∧ Header.Declared raw.header.words p ∧
      signs d.header.words = signs raw.header.words ∧ SameMarkers p.frame q.frame := by
  obtain ⟨raw,p,loc,site_,opening,parsed,hdr,scope⟩ := site.retyped has
  exact ⟨raw,p,loc,site_,opening,parsed,by rw [hdr,header types opening],
    by rw [scope]; exact retyped _ _ (Linked.lexical_fields parsed)⟩

theorem authored (site : File.NamedSite types file rows d) (has : d.procedure = some q) :
    ∃ raw p, File.Site file rows raw ∧ raw.procedure = some p ∧ Header.Declared raw.header.words p ∧
      signs d.header.words = signs raw.header.words ∧ SameMarkers p.frame q.frame := by
  obtain ⟨raw,p,_,result⟩ := authored_at site has
  exact ⟨raw,p,result⟩

end ViveProofs.CoreSyntax.Protocol
