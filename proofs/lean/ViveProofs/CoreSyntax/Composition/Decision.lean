-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Modules

/-! Decide an existential semantic clause by running the reader whose
    accepted results characterize it. -/
namespace ViveProofs.CoreSyntax.Composition

def existsOk (x : Except String α) : Decidable (∃ y, x = .ok y) :=
  match x with
  | .ok y => .isTrue ⟨y,rfl⟩
  | .error _ => .isFalse (fun ⟨_,h⟩ => nomatch h)

def found (x : Except String α) (p : α → Prop) (dec : DecidablePred p) :
    Decidable (∃ y, x = .ok y ∧ p y) :=
  match x with
  | .error _ => .isFalse (fun ⟨_,h,_⟩ => nomatch h)
  | .ok y =>
    match dec y with
    | .isTrue h => .isTrue ⟨y,rfl,h⟩
    | .isFalse h => .isFalse (fun ⟨_,eq,yes⟩ => h ((Except.ok.inj eq).symm ▸ yes))

def test {p : α → Prop} (read : Except String α) (iff_ : ∀ x, read = .ok x ↔ p x) : Decidable (∃ x, p x) :=
  letI := existsOk read
  decidable_of_iff (∃ x, read = .ok x) (exists_congr iff_)

def sentence (sg : Grammar.Closed g) (rule path text) (profile) (first := 1) :
    Decidable (Grammar.Sentence g rule path text profile first) :=
  decidable_of_iff ((Grammar.recognize g rule path text profile first).isOk) (Grammar.recognize_iff sg profile first)

end ViveProofs.CoreSyntax.Composition
