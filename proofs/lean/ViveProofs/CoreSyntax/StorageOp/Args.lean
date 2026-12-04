-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! Combine independently selected arguments into their exact
    instruction constructor. -/
namespace ViveProofs.CoreSyntax.StorageOp.Args

def one (f : α → ω) (a : α → Prop) (out : ω) := ∃ x, a x ∧ f x = out

def two (f : α → β → ω) (a : α → Prop) (b : β → Prop) (out : ω) :=
  ∃ x y, a x ∧ b y ∧ f x y = out

def three (f : α → β → γ → ω) (a : α → Prop) (b : β → Prop) (c : γ → Prop) (out : ω) :=
  ∃ x y z, a x ∧ b y ∧ c z ∧ f x y z = out

def four (f : α → β → γ → δ → ω) (a : α → Prop) (b : β → Prop) (c : γ → Prop) (d : δ → Prop) (out : ω) :=
  ∃ x y z t, a x ∧ b y ∧ c z ∧ d t ∧ f x y z t = out

end ViveProofs.CoreSyntax.StorageOp.Args
