-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Fields

/-!
# Structural operations in a partially known frame

A record preserves separately modeled fields through
packing, moving, borrowing and unpacking. A known variant
discriminant selects the actual branch, recovering its
payload on a successful consuming match.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

def content : Fact → Option (List Fact)
  | .group .record xs => some xs.toList
  | _ => none

theorem Holds.listed (seen : Holds f (some (.record xs))) (expected : content f = some fs) : Together fs xs := by
  cases f <;> try contradiction
  obtain ⟨rfl,h⟩ := seen.members rfl
  cases Option.some.inj expected
  exact h.contents

theorem Together.record (seen : Together fs vs) : Holds (Propagation.record fs) (some (.record vs)) := seen.fits.group rfl

def tag (p : Fact) : Option (Nat × List Fact) := do
  let (.word k :: vs) ← content p | none
  return (k.toNat,vs)

theorem tagged (fit : Fits s t) (v : variantAt t i false = .ok (alt,xs)) (h : tag s[i]! = some (n,fs)) :
    alt = n ∧ Together fs xs := by
  obtain ⟨p,got,rest⟩ := Result.bind_ok v
  obtain ⟨_,same,rest⟩ := Result.bind_ok rest
  cases Except.ok.inj same
  dsimp only at rest
  split at rest <;> try contradiction
  rename_i val vs
  cases Except.ok.inj rest
  unfold tag at h
  cases c : content s[i]! <;> simp only [c,bind,Option.bind] at h <;> try contradiction
  split at h <;> try contradiction
  rename_i label labels
  cases Option.some.inj h
  have both := (fit.read got).listed c
  cases both.1
  exact ⟨rfl,both.2⟩

def selectCase (s : Store) (i alt : Nat) (ids : List Nat) : Option (Primitive s (.caseOf i alt ids false)) := do
  let ⟨(key,fs),h⟩ ← (tag s[i]!).attach
  if yes : key = alt then
    return certain s _ true (publish (s.set! i .vacant) ids fs) (by
      intro _ _ _ out fit raw
      obtain ⟨⟨n,values⟩,seen,more⟩ := Result.bind_ok raw
      obtain ⟨rfl,match_⟩ := tagged fit seen h
      simp only [yes,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at more
      cases Except.ok.inj more
      exact ⟨rfl,(fit.set .vacant _).publish match_ _⟩)
  else
    return certain s _ false s (by
      intro _ _ _ out fit raw
      obtain ⟨⟨n,values⟩,seen,more⟩ := Result.bind_ok raw
      obtain ⟨rfl,_⟩ := tagged fit seen h
      simp [yes] at more
      cases more
      exact ⟨rfl,fit⟩)

def records : Reader
  | s,.caseOf i alt ids false => selectCase s i alt ids
  | s,.move src dst => some (certain s _ true ((s.set! src .vacant).set! dst s[src]!) (by
      intro _ _ _ out fit raw
      obtain ⟨_,live,h⟩ := Result.bind_ok raw
      cases Except.ok.inj h
      exact ⟨rfl,(fit.set .vacant _).set (fit.read live) _⟩))
  | s,.pack dst ids => some (certain s _ true ((vacate s ids).set! dst (record (ids.map (s[·]!)))) (by
      intro _ _ _ out fit raw
      obtain ⟨_,got,h⟩ := Result.bind_ok raw
      cases Except.ok.inj h
      exact ⟨rfl,(fit.vacate _).set (gather got fit).record _⟩))
  | s,.inject dst k ids =>
    let payload := record (.word k.toUInt64 :: ids.map (s[·]!))
    some (certain s _ true ((vacate s ids).set! dst payload) (by
      intro _ _ _ out fit raw
      obtain ⟨vs,got,h⟩ := Result.bind_ok raw
      cases Except.ok.inj h
      have record_ : Together (Fact.word k.toUInt64 :: ids.map (s[·]!)) (Value.word k.toUInt64 :: vs) := ⟨.word,gather got fit⟩
      exact ⟨rfl,(fit.vacate _).set record_.record _⟩))
  | s,.unpack src ids => do
    let ⟨fs,known⟩ ← (content s[src]!).attach
    return certain s _ true (publish (s.set! src .vacant) ids fs) (by
      intro _ _ _ out fit raw
      obtain ⟨v,live,h⟩ := Result.bind_ok raw
      cases v <;> try contradiction
      cases Except.ok.inj h
      exact ⟨rfl,(fit.set .vacant _).publish ((fit.read live).listed known) _⟩)
  | s,.borrow dst src path =>
    some (certain s _ true (s.set! dst (reference (place s src path))) (by
      intro _ _ _ out fit raw
      obtain ⟨v,live,h⟩ := Result.bind_ok raw
      cases Except.ok.inj h
      exact ⟨rfl,fit.set (fit.place live).reference _⟩))
  | s,.scalar dst (.project src path) =>
    some (success s _ (s.set! dst (place s src path)) (by
      intro _ _ _ out fit raw ok
      obtain ⟨p,projected,h⟩ := Result.bind_ok raw
      obtain ⟨v,live,got⟩ := Result.bind_ok projected
      cases Except.ok.inj got
      cases Except.ok.inj h
      exact fit.set (fit.place live) _))
  | _,_ => none

end ViveProofs.Ownership.Termination.Propagation
