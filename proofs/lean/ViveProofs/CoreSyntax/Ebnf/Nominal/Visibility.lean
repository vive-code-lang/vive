-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Words

/-! Visibility and mobility prefixes in the maintained products
    and sealed variants. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
open Grammar.Rule (ref)
open Physical.Nominal (Modifiers)

private theorem keyword (s : String) : Written g (mod s) [s] := (Written.lit s).present

theorem stored (r : Rules g) (h : Modifiers.allowed m .record) (d : Written g body words) :
    Written g (ref "storage-record") (m.text .record words) := by
  apply Written.grant (link := r.forms _ record (by simp [shapes]))
  have start := (Written.lit "record").seq d
  cases m with
  | plain => exact Written.absent.seq (Written.absent.seq start)
  | hidden => exact (keyword "private").seq (Written.absent.seq start)
  | mobile => exact Written.absent.seq ((keyword "mobile").seq start)
  | hiddenMobile => exact (keyword "private").seq ((keyword "mobile").seq start)
  | sealed | sealedMobile => cases h

theorem resident (r : Rules g) (h : Modifiers.allowed m .resource) (d : Written g body words) :
    Written g (ref "storage-resource") (m.text .resource words) := by
  apply Written.grant (link := r.forms _ resource (by simp [shapes]))
  have start := (Written.lit "resource").seq d
  cases m with
  | plain => exact Written.absent.seq start
  | hidden => exact (Written.lit "private").left.present.seq start
  | mobile => exact (Written.lit "mobile").right.present.seq start
  | hiddenMobile | sealed | sealedMobile => simp [Modifiers.allowed] at h

theorem taggedHeader (r : Rules g) (h : Modifiers.allowed m .variant) (d : Written g options words) :
    Written g (ref "storage-variant") (m.text .variant words) := by
  apply Written.grant (link := r.forms _ variant (by simp [shapes]))
  have start := (Written.lit "variant").seq d
  cases m with
  | plain => exact Written.absent.seq (Written.absent.seq start)
  | mobile => exact Written.absent.seq ((keyword "mobile").seq start)
  | hidden => exact (Written.lit "private").left.present.seq (Written.absent.seq start)
  | hiddenMobile => exact (Written.lit "private").left.present.seq ((keyword "mobile").seq start)
  | sealed => exact (Written.lit "sealed").right.present.seq (Written.absent.seq start)
  | sealedMobile => exact (Written.lit "sealed").right.present.seq ((keyword "mobile").seq start)

theorem table (r : Rules g) (h : Modifiers.allowed m .record) (fixed : m.movable = false)
    (label : Written g symbol [n]) (fields : Written g (ref "vtable-members") ws) :
    Written g (ref "storage-vtable") (m.text .record (n :: "vtable" :: (ws ++ ["\n"]))) := by
  apply Written.grant (link := r.forms _ vtable (by simp [shapes]))
  have start := (Written.lit "record").seq (label.seq ((Written.lit "vtable").seq (fields.seq Written.nl)))
  cases m with
  | plain => exact Written.absent.seq start
  | hidden => exact (keyword "private").seq start
  | sealed | sealedMobile => cases h
  | mobile | hiddenMobile => cases fixed

end ViveProofs.CoreSyntax.Ebnf.Nominal.Rules
