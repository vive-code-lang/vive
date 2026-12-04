-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Vocabulary
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Shapes

/-! The opening mode selects one of the Core productions. Each
    complete Surface payload contributes one grammar terminal
    whose internal derivation uses the paired S0 vocabulary. -/
namespace ViveProofs.CoreSyntax.Composition.SurfaceRegion
open Grammar (Rules Closed Derives)
open Ebnf.StorageProc (Link destination valueBody frameBody embedding shapes)

def target : Option String → List (List String)
  | none => []
  | some n => [["->"],[n]]

def intro_ (m : Bool) (dst : Option String) := if m then [["frame"]] else target dst

def tape (x : Region) := ["surface"] :: (intro_ x.mixed x.dest ++ [[x.code],["\n"]])

theorem Located.opener (h : Located text x) : Vive.Source.lineTokens x.first.slice =
    "surface" :: (intro_ x.mixed x.dest).flatten ++ ["{"] := by
  have op := h.opening
  generalize Vive.Source.lineTokens x.first.slice = words, x.mixed = mode, x.dest = dst at *
  cases op <;> rfl

private theorem aim_ (names : ∀ n ∈ dst.toList, Header.Name n) : Joined sg path line cg destination (target dst) := by
  cases dst with
  | none => exact .absent
  | some n =>
    have h : Ebnf.Accepts cg (.token "NAME") [n] := Ebnf.name_iff.mpr ⟨n,rfl,names n (by simp)⟩
    exact .present (.seq (mark "->") (retained (Ebnf.grouped h)))

private theorem payload (closed : Closed sg) (name_ : ∀ n ∈ dst.toList, Header.Name n)
    (ok : Language sg path line mode code) :
    Joined sg path line cg (.alt valueBody frameBody) (intro_ mode dst ++ [[code]]) := by
  cases mode
  · exact .left (.seq (aim_ name_) (inner closed ok))
  · exact .right (.seq (mark "frame") (inner closed ok))

theorem Valid.embedded (r : Link cg) (closed : Closed sg) (ok : Valid sg path x) :
    Joined sg path x.first.number cg (.ref "storage-embedded") (tape x) := by
  have next := payload (cg := cg) closed ok.1 ok.2
  have body_ := Derives.seq (mark "surface") (Derives.seq next newline)
  refine .ref (r.forms "storage-embedded" embedding (by simp [shapes])) ?_
  simpa [tape] using body_

end ViveProofs.CoreSyntax.Composition.SurfaceRegion
