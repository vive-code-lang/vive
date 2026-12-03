-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.RecordSyntax

/-! A declaration has at most one root anchor or pair of
    independently scoped fields. The via clause names the anchored field. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Source (RecordMembers)

inductive Origin : List String → Option String → Option String → Option (String × String) → List String → Prop
  | via : Origin ("anchored" :: n :: "via" :: field :: rest) (some n) (some field) none rest
  | anchor (plain : ∀ field tail, rest ≠ "via" :: field :: tail) :
      Origin ("anchored" :: n :: rest) (some n) none none rest
  | pair : Origin ("paired" :: a :: b :: rest) none none (some (a,b)) rest
  | plain (noAnchor : ∀ n tail, ws ≠ "anchored" :: n :: tail)
      (noPair : ∀ a b tail, ws ≠ "paired" :: a :: b :: tail) : Origin ws none none none ws

def originWords (anchor via : Option String) (pair : Option (String × String)) : List String :=
  match anchor, via, pair with
  | some n, some f, _ => ["anchored",n,"via",f]
  | some n, none, _ => ["anchored",n]
  | none, _, some (a,b) => ["paired",a,b]
  | _, _, _ => []

theorem Origin.words (h : Origin ws a v p tail) : ws = originWords a v p ++ tail := by
  cases h <;> rfl

theorem origins_iff : RecordMembers.origins ws = (a,v,p,tail) ↔ Origin ws a v p tail := by
  constructor
  · intro h
    unfold RecordMembers.origins at h
    split at h
    · cases h; exact .via
    · cases h; exact .anchor (by assumption)
    · cases h; exact .pair
    · cases h; exact .plain (by assumption) (by assumption)
  · intro h
    cases h with
    | via | pair => rfl
    | anchor plain => unfold RecordMembers.origins; split <;> simp_all
    | plain noAnchor noPair =>
      unfold RecordMembers.origins; split <;> simp_all

end ViveProofs.CoreSyntax.Physical.Nominal
