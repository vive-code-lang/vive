-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Profile

/-! The nominal scope selected by file imports substitutes type
    annotations around a procedure's protocol markers. The state
    following a marker's colon denotes the same protocol state even
    when an imported type has that name. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Source (Field Signature Declaration)
open Vive.Surface.Frame (TypeNames)
open Schemas.Groups (Fields)

theorem slot (types : TypeNames) : Stable types.slot := by
  intro w
  unfold TypeNames.slot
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
  · exact Bool.eq_false_iff.mpr has

private theorem args (types : TypeNames) (fs : List Field) :
    identities (fs.map types.field) = identities fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp_all [identities,TypeNames.field]

theorem renamed (types : TypeNames) (authored : Fields s) : SameMarkers s (types.signature s) :=
  .lists (lexical authored) (lexical (Linked.bindings authored types)) (args types _).symm
    ⟨rfl,((slot types).map _).symm⟩ ⟨rfl,((slot types).map _).symm⟩

theorem declared (types : TypeNames) (sig : d.procedure = some p) (authored : Fields p.frame) :
    ∃ q, (types.declaration d).procedure = some q ∧ SameMarkers p.frame q.frame := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,span_eq,pure_bind]
  split
  · exact ⟨_,sig,.refl _⟩
  · exact ⟨_,rfl,renamed _ authored⟩

private theorem map_after (types : TypeNames) (head : List String) :
    signs (head.takeWhile (· != "in") ++ (head.dropWhile (· != "in")).map types.slot) = signs head := by
  have append_ (as bs : List String) : signs (as ++ bs) = signs as ++ signs bs := List.filter_append ..
  rw [append_,(slot types).map,←append_,List.takeWhile_append_dropWhile]

theorem header (types : TypeNames) (sig : d.procedure = some p) :
    signs (types.declaration d).header.words = signs d.header.words := by
  unfold TypeNames.declaration
  simp only [Id.run,sig,span_eq,pure_bind]
  split
  · rfl
  · exact map_after _ _

private theorem body (types : TypeNames) (d : Declaration) : (types.coreBody d).procedure = d.procedure := by
  unfold TypeNames.coreBody
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem authored_at (site : File.NamedSite types file rows d) (has : d.procedure = some q) :
    ∃ raw p, d.header.number = raw.header.number ∧ File.Site file rows raw ∧ raw.procedure = some p ∧ Header.Declared raw.header.words p ∧
      signs d.header.words = signs raw.header.words ∧ SameMarkers p.frame q.frame := by
  obtain ⟨raw,where_,rfl,coord,_⟩ := site.original
  obtain ⟨_,_,_,_,_,_,int,_⟩ := show File.Site file rows raw from where_
  obtain ⟨p,opening,parsed⟩ := int.declared
  obtain ⟨p',sig,same⟩ := declared types opening (Linked.lexical_fields parsed)
  rw [body,sig] at has
  cases Option.some.inj has
  exact ⟨raw,p,congrArg (·.2.1) coord,where_,opening,by rw [int.opening]; exact parsed,
    by rw [File.Names.header,header types opening],same⟩

theorem authored (site : File.NamedSite types file rows d) (has : d.procedure = some q) :
    ∃ raw p, File.Site file rows raw ∧ raw.procedure = some p ∧ Header.Declared raw.header.words p ∧
      signs d.header.words = signs raw.header.words ∧ SameMarkers p.frame q.frame := by
  obtain ⟨raw,p,_,result⟩ := authored_at site has
  exact ⟨raw,p,result⟩

end ViveProofs.CoreSyntax.Protocol
