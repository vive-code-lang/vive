-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Protected

/-! Physical inference can fill a bare formal. It preserves a
    previously typed exposed word and its nominal identity. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Field Formal Signature Module Declaration)
open Vive.Frontend.Layouts (Facts Site annotate annotateField annotated infer)
open Layouts (Matches)
open Header (bind_iff)

private def fill (facts : Facts) (site : Site) (x : Formal) := {x with type := x.type.orElse (fun _ => facts[(site,x.name)]?)}
private def applyFacts (facts : Facts) (site : Site) (s : Signature) :=
  {s with entry := s.entry.map (annotateField facts site)}

private theorem formals (xs : Signature) (facts : Facts) (site : Site) :
    (applyFacts facts site xs).formals = xs.formals.map (fill facts site) := by
  unfold applyFacts Signature.formals
  dsimp only
  generalize xs.entry = fields_
  induction fields_ with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp only [List.map_cons,annotateField,List.filterMap_cons,ih]
    case slot => rfl

private theorem unique (ns : UniqueNames (applyFacts facts site s)) : UniqueNames s := by
  simpa [UniqueNames,formals,List.map_map,fill,Function.comp_def] using ns

private theorem keeps (h : Safe ms path s) (facts : Facts) (site : Site) : Safe ms path (applyFacts facts site s) := by
  intro f m id_ source tag external lex
  rw [formals] at m
  obtain ⟨x,at_,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,t⟩ := h _ at_ _ _ tag external lex
  exact ⟨e,by simp [fill,t,Option.orElse]⟩

private theorem updated (h : Protocol.Lexical s) (facts : Facts) (site : Site) : Protocol.Lexical (applyFacts facts site s) := by
  intro f mem
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  have before := h x m
  cases x with
  | slot => simpa [annotateField,Protocol.slot_tag] using before
  | capability | group => exact before

private theorem labels (fs : List Field) (facts : Facts) (site : Site) :
    Protocol.identities (fs.map (annotateField facts site)) = Protocol.identities fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp_all [Protocol.identities,annotateField]

private theorem Individuals.infer (h : Individuals raw s) (facts : Facts) (site : Site) :
    Individuals raw (applyFacts facts site s) := by
  refine ⟨?_,?_,h.yes,h.no⟩
  · intro x old ann
    rw [formals]
    refine List.mem_map.mpr ⟨x,h.typed x old ann,?_⟩
    obtain ⟨ty,t⟩ := Option.isSome_iff_exists.mp ann
    have same : x.type.orElse (fun _ => facts[(site,x.name)]?) = x.type := by simp [t,Option.orElse]
    simp [fill,same]
  · intro x mem
    rw [formals] at mem
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
    exact h.names y m

theorem Prepared.annotated (h : Prepared ms file raw s) (facts : Facts) (site : Site) :
    Prepared ms file raw (applyFacts facts site s) := by
  have after := updated h.lexical facts site
  refine ⟨fun names => keeps (h.safe (unique names)) facts site,after,h.markers.trans ?_,h.individuals.infer facts site⟩
  exact .lists h.lexical after (labels s.entry facts site).symm ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

theorem Retained.annotated (h : Retained ms file d e) (facts : Facts) :
    Retained ms file d (annotate facts file e) := by
  have body : (annotate facts file e).body = e.body := by unfold annotate; split <;> rfl
  refine ⟨h.1.trans (Layouts.annotated_decl ..),by rw [body]; exact h.2.1,?_⟩
  intro q got
  cases at_ : e.procedure <;> simp only [annotate,at_,Option.some.injEq,reduceCtorEq] at got
  case some p =>
    subst q
    obtain ⟨raw,mem,property⟩ := h.2.2 p at_
    exact ⟨raw,mem,fun lexical => (property lexical).annotated facts _⟩

private theorem post {f : β → β} {rel : α → β → Prop} (xs : Matches rel as bs) (step : ∀ a b, rel a b → rel a (f b)) :
    Matches rel as (bs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (step _ _ x) ih

theorem Kept.annotated (h : Kept ms a b) (facts : Facts) : Kept ms a (Vive.Frontend.Layouts.annotated facts b) := by
  obtain ⟨file,original⟩ := h
  refine ⟨file,?_⟩
  simp only [Vive.Frontend.Layouts.annotated,Array.toList_map,file]
  exact post original (fun _ _ h => h.annotated facts)

theorem preserved (ok : Matches (Kept ms) ms us) : Matches (Kept ms) ms (infer us) := by
  unfold infer Vive.Frontend.Layouts.annotations
  split
  · exact post ok (fun _ _ h => h.annotated _)
  · exact ok

theorem resolved (ok : Vive.Frontend.Layouts.resolve ms = .ok us) : Matches (Kept ms) ms us := by
  unfold Vive.Frontend.Layouts.resolve Vive.Frontend.Layouts.withLayouts at ok
  obtain ⟨fs,spec,tail⟩ := bind_iff.mp ok
  have c := frames_iff.mp spec
  split at tail
  · cases tail; exact preserved (Matches.refl (fun _ => Kept.refl) ms)
  · obtain ⟨_,run,done⟩ := bind_iff.mp tail
    cases done
    exact preserved (Matches.mapM (fun _ _ h => produced c h) run)

end ViveProofs.CoreSyntax.Schemas.Groups
