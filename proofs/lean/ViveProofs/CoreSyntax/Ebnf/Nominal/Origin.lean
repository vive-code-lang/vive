-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Words

/-! Each root or paired origin has a complete terminal sequence. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
open Grammar.Rule (ref)
open Physical.Nominal (Selected LinkName PairNames Attributes originWords)

private theorem anchorWord (r : Rules g) (anchor : Selected (Types.Denotes scope ps) root t)
    (viaName : Selected LinkName link l) (pair : Selected PairNames pair_ p) :
    Written g (opt "record-origin") (originWords root link pair_) := by
  have a : Grammar.Grants g "record-origin" anchored := r.forms _ _ (by simp [shapes])
  have b : Grammar.Grants g "record-origin" paired := r.forms _ _ (by simp [shapes])
  cases anchor with
  | some ty =>
    cases viaName with
    | absent =>
      exact (((Written.lit "anchored").seq ((r.typ ty).seq Written.absent)).grant a).present
    | some n =>
      have part := (Written.lit "via").seq (Written.name (g := g) n.1)
      exact (((Written.lit "anchored").seq ((r.typ ty).seq part.present)).grant a).present
  | absent =>
    cases pair with
    | absent => exact Written.absent
    | some ns =>
      have names := (Written.name (g := g) ns.1.1).seq (Written.name ns.2.1)
      exact (((Written.lit "paired").seq names).grant b).present

theorem origin (r : Rules g) (a : Attributes scope raw m attrs_) :
    Written g (opt "record-origin") (originWords m.anchor m.viaField m.paired) :=
  anchorWord r a.anchor a.viaName a.paired

end ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
