-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Frame
import ViveProofs.CoreSyntax.Frame.Groups.Individual
import ViveProofs.CoreSyntax.Protocol.Expansion

namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Field Signature frameMarker)

/-- No authored name can take an issued layout's key. -/
theorem inaccessible_key (symbol : String) : ¬ Header.Name (Vive.Source.frameKey symbol) := by
  unfold Vive.Source.frameKey
  split
  · intro h
    have blocked : '#' ∉ ("#`frame_" ++ symbol).toList :=
      h.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
    exact blocked (by simp [String.toList])
  · rename_i bad
    intro h
    exact bad ((Grammar.Lexical.name_iff symbol true).mpr h)

/-- A lexical reference can reach an issued layout only by binding
    its name in the supplied scope. Even an empty state needs the binding. -/
theorem binding_required (path : Header.GroupPath w)
    (read : Vive.FrameSyntax.resolve fs (Vive.Source.frameMarker labels w) = .ok u)
    (issued : u.frame.key = Vive.Source.frameKey symbol) :
    ∃ key, Vive.Source.frameLabel? (labels[·]?) (w.drop 1) = some key := by
  cases hit : Vive.Source.frameLabel? (labels[·]?) (w.drop 1)
  case some key => exact ⟨key,rfl⟩
  have unchanged : Vive.Source.frameMarker labels w = w := by simp [Vive.Source.frameMarker,hit]
  exfalso
  rw [unchanged] at read
  unfold Vive.FrameSyntax.resolve at read
  obtain ⟨⟨n,state⟩,ref,got⟩ := Header.bind_iff.mp read
  have member : n ∈ Vive.Source.splitFields (w.drop 1) '.' := by
    unfold Vive.FrameSyntax.reference at ref
    split at ref <;> cases ref <;> simp_all
  have lexical := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Header.path_iff.mpr path)).2) _ member
  dsimp only at got
  split at got
  · rename_i f found
    obtain ⟨_,_,result⟩ := Header.bind_iff.mp got
    cases result
    rw [fs.first] at found
    have key := List.find?_some (p := fun f : Vive.FrameSyntax.Frame => f.key == n) found
    rw [←eq_of_beq key,issued] at lexical
    exact inaccessible_key symbol ((Grammar.Lexical.name_iff _ true).mp lexical)
  · contradiction

abbrev frameLabels (m : Vive.Source.Module) := Std.HashMap.ofList m.frameNames

abbrev inFile (m : Vive.Source.Module) (layouts : List Vive.FrameSyntax.Frame) : Vive.Frontend.Layouts.Scope :=
  {layouts,names := frameLabels m}

abbrev issued (m : Vive.Source.Module) (p : Vive.Source.Procedure) : Vive.Source.Procedure :=
  {p with frame := p.frame.bindFrames (frameLabels m)}

abbrev inHeader (m : Vive.Source.Module) (layouts : List Vive.FrameSyntax.Frame)
    (p : Vive.Source.Procedure) (ns : Option String) :=
  (inFile m layouts).forEntry (issued m p).frame.entry ns

private def field (names : Std.HashMap String String) : Field → Field
  | .group w => .group (frameMarker names w)
  | x => x

theorem Fields.bound (h : Fields s) (names) : Fields (s.bindFrames names) := by
  unfold Signature.bindFrames
  split
  · exact h
  intro x mem
  obtain ⟨item,where_,rfl⟩ := List.mem_map.mp mem
  have before := h _ where_
  cases item with
  | group => exact bound_marker.mpr before
  | slot | capability => exact before

private theorem stable (names) : Protocol.Stable (frameMarker names) := by
  intro w
  by_cases h : marked '%' w
  · have q := (bound_marker (labels := names)).mpr h
    unfold marked at h q
    have none_ : ¬w.startsWith "@" := by rw [Protocol.marker,h]; decide
    have no : ¬(frameMarker names w).startsWith "@" := by rw [Protocol.marker,q]; decide
    simp [no,none_]
  · rw [bound_literal h]
    simp

private theorem identities (names) (xs) :
    Protocol.identities (xs.map (field names)) = Protocol.identities xs := by
  induction xs with
  | nil => rfl
  | cons f xs ih => cases f <;> simp_all [Protocol.identities,field]

theorem Fields.markers (h : Fields s) (names) : Protocol.SameMarkers s (s.bindFrames names) := by
  have now := h.bound names
  unfold Signature.bindFrames at now ⊢
  split at now <;> simp_all only [if_true,if_false]
  · exact .refl _
  exact .lists (Protocol.lexical h) (Protocol.lexical now) (identities names _).symm
    ⟨rfl,((stable names).map _).symm⟩ ⟨rfl,((stable names).map _).symm⟩

theorem Individuals.unbound {names : Std.HashMap String String} (h : Individuals (s.bindFrames names) t) : Individuals s t := by
  unfold Signature.bindFrames at h
  split at h
  · exact h
  refine ⟨?_,h.names,?_,?_⟩
  · intro f mem ty
    apply h.typed _ ?_ ty
    apply Layouts.Index.formal_iff.mpr
    exact List.mem_map.mpr ⟨_,Layouts.Index.formal_iff.mp mem,rfl⟩
  · intro w m off; exact h.yes _ (List.mem_map.mpr ⟨w,m,bound_literal off⟩) off
  · intro w m off; exact h.no _ (List.mem_map.mpr ⟨w,m,bound_literal off⟩) off

end ViveProofs.CoreSyntax.Schemas.Groups
