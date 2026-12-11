-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Lines.Projection.SourceRows
import ViveProofs.Imports.Direct

/-! A name selected by a direct import, a reachable origin or the
    external vocabulary retains its provider's single-line fields. -/
namespace ViveProofs.Parser.Family.Lines.Projection
open Vive.Source (Files DeclarationIndex FrameInterface Projections ProjectionScopes)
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
      guard (paths.contains file)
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

private def Projected (ps : Projections) :=
  ∀ (name : String) source, ps.groups[name]? = some source ∨ source ∈ ps.generated → Books source.2.get

private theorem Projected.insert (old : Projected ps) (ok : Books provider.2.get) :
    Projected (ps.insert key provider) := by
  intro name source hit
  cases key with
  | table _ => exact old name source hit
  | generated =>
    simp only [Projections.insert,List.mem_cons] at hit
    rcases hit with found | rfl | found
    · exact old name source (.inl found)
    · exact ok
    · exact old name source (.inr found)
  | codes _ =>
    simp only [Projections.insert,Std.TreeMap.getElem?_insert] at hit
    rcases hit with found | found
    · split at found
      · cases Option.some.inj found
        exact ok
      · exact old name source (.inl found)
    · exact old name source (.inr found)

private def Routed (scopes : ProjectionScopes) := ∀ file, Projected (scopes.getD file {})

private theorem projected (f : Files) :
    Routed (f.projectionIndex select external headers_ pending) := by
  have initial : Routed {} ∧ Projected {} := by simp [Routed,Projected]
  unfold Files.projectionIndex
  split
  · exact initial.1
  dsimp only
  let ready (p : ProjectionScopes × Projections) := Routed p.1 ∧ Projected p.2
  suffices ready _ from this.1
  apply List.foldlRecOn (motive := ready)
  · exact initial
  rintro ⟨prior,earlier⟩ have_ component _
  apply List.foldlRecOn (motive := ready)
  · exact have_
  rintro ⟨scopes,current⟩ ok file _
  have saved : Routed (scopes.insert file earlier) := by
    intro dep
    rw [Std.HashMap.getD_insert]
    split <;> first | exact have_.2 | exact ok.1 dep
  dsimp only
  split
  · exact ⟨saved,ok.2⟩
  · refine ⟨saved,?_⟩
    apply List.foldlRecOn (motive := Projected)
    · exact ok.2
    intro table keep key _
    apply keep.insert
    change Books (Vive.Source.projectedCodes _ _ _ _)
    unfold Vive.Source.projectedCodes
    split
    · exact codeHeaders_books
    · exact init

theorem declarationCodes {files : Files}
    (parsed : ∀ file m, files.declaredModule? file = some m →
      ∀ d ∈ m.declarations, d.header.words.head? = some "codes" → Raw d.body)
    (external_ : Books external) (path : String) : Books (files.declarationCodes external path) := by
  let index := files.declarationIndex external
  have indexed : Indexed index.1 ∧ Routed index.2.get := by
    unfold index Files.declarationIndex
    dsimp only
    constructor
    · apply List.foldlRecOn (motive := fun s : DeclarationIndex × Std.HashMap String (String × List Vive.Source.Collection) => Indexed s.1)
      · exact ⟨fun _ => by simpa using init,by simp⟩
      · rintro ⟨i,p⟩ h ⟨f,s⟩ _
        exact h.add (earlyProvider_books (parsed f))
    · exact projected _
  intro k g hit
  simp only [Files.declarationCodes,Files.importCodes,Library.group?,Std.HashMap.getElem?_empty] at hit
  rcases choice (b:=external.group? k <|> (index.2.get.getD path {}).lookup? _ k) hit with direct_ | indirect
  · exact indexed.1.scope k g direct_
  rcases choice indirect with imported | fallback
  · exact external_ k g imported
  · unfold Projections.lookup? Vive.Source.Projection.select? at fallback
    obtain ⟨⟨owner,rows⟩,found,pick⟩ := List.exists_of_findSome?_eq_some fallback
    simp only [List.mem_append,Option.mem_toList] at found
    dsimp only at pick
    split at pick
    · exact indexed.2 path k (owner,rows) found k g pick
    · contradiction

end ViveProofs.Parser.Family.Lines.Projection
