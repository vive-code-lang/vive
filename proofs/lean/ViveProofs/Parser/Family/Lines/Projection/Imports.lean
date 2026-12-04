-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.SourceRows
import ViveProofs.Imports.Direct

/-! A name selected by a direct import, a reachable origin or the
    external vocabulary retains its provider's single-line fields. -/
namespace ViveProofs.Parser.Family.Lines.Projection
open Vive.Source (Files DeclarationIndex FrameInterface)
open Vive.Surface.Frame renaming Codes → Library

private theorem choice {a b : Option α} (hit : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a <;> simp_all

private structure Indexed (i : DeclarationIndex) : Prop where
  header : ∀ file, Books (i.headers.getD file {}).codes
  origin : ∀ (k f : String) g, i.origins[k]? = some (f,g) → Book g

private theorem direct {k : String} (h : Books env) (hit : env.direct[k]? = some g) : Book g :=
  h k g (by simp [Library.group?,hit])

private theorem Indexed.add {provider : FrameInterface} (h : Indexed i) (ok : Books provider.codes) :
    Indexed (i.add file provider) := by
  unfold DeclarationIndex.add
  split
  · exact h
  constructor
  · intro f
    dsimp only
    rw [Std.HashMap.getD_insert]
    split <;> first | exact ok | exact h.header f
  · intro k f g hit
    dsimp only at hit
    rw [Imports.added] at hit
    rcases choice hit with here | old
    · obtain ⟨_,found,eq⟩ := Option.map_eq_some.mp here
      cases eq
      exact direct ok found
    · exact h.origin k f g old

private theorem Indexed.scope (h : Indexed i) :
    Books (FrameInterface.importProviders calls deps i.headers i.origins paths).codes := by
  intro k g hit
  let env := Imports.direct i.headers deps {calls}
  have local_ (pick : env.codes.direct[k]? = some g) : Book g := by
    rcases Imports.local_or_direct pick with empty | ⟨f,_,found⟩
    · simp at empty
    · exact direct (h.header f) found
  unfold FrameInterface.importProviders at hit
  dsimp only at hit
  split at hit
  · change (env.codes.direct[k]? <|> (do
      let (file,v) ← i.origins[k]?
      guard (paths.get.contains file)
      return v)) = some g at hit
    rcases choice hit with pick | read
    · exact local_ pick
    obtain ⟨⟨file,v⟩,found,allowed⟩ := Option.bind_eq_some.mp read
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp allowed
    cases Option.some.inj eq
    exact h.origin k file _ found
  · change env.codes.group? k = some g at hit
    rw [Library.group?,Imports.indirect_inherited] at hit
    exact local_ (by simpa using hit)

theorem declarationCodes {files : Files}
    (parsed : ∀ file m, files.declaredModule? file = some m →
      ∀ d ∈ m.declarations, d.header.words.head? = some "codes" → Raw d.body)
    (external_ : Books external) (path : String) : Books (files.declarationCodes external path) := by
  have indexed : Indexed files.declarationIndex := by
    unfold Files.declarationIndex
    apply List.foldlRecOn (motive := Indexed)
    · exact ⟨fun _ => by simpa using init,by simp⟩
    · rintro i h ⟨f,s⟩ _
      exact h.add (earlyProvider_books (parsed f))
  intro k g hit
  simp only [Files.declarationCodes,Library.group?,Std.HashMap.getElem?_empty] at hit
  rcases choice (b:=external.group? k) hit with local_ | fallback
  · exact indexed.scope k g local_
  · exact external_ k g fallback

end ViveProofs.Parser.Family.Lines.Projection
