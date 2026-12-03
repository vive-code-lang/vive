-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Semantics
import ViveProofs.Expressions.Word

namespace ViveProofs.Expressions
open Vive.Compiler.Correspondence

theorem Emits.advances (emitted : Emits s st actions) (size : e.size = s.actions.size + 1)
    (ext : Arithmetic.Extension e next actions.length) : Advances e next st := by
  have length := congrArg List.length emitted.actionsEq
  simp only [Array.length_toList,List.length_append] at length
  exact ⟨by rw [ext.size,size,length]; omega, ext.holds⟩

/-- The compiler emits a fixed sequence. Its execution in each environment
    agrees with the source operation on the two values held there. -/
abbrev Computes (s st : Expression.State) (sym a b : Symbol) (op : UInt64 → UInt64 → Option UInt64) :=
  ∃ actions, Emits s st actions ∧ ∀ {env x y}, env.size = s.actions.size + 1 →
    Arithmetic.Holds env a x → Arithmetic.Holds env b y →
    Simulates env st actions sym (op x y)

theorem binary_computes (op : Vive.Core.IR.Bin) (s : Expression.State) (a b : Symbol) :
    Computes s {s with actions := s.actions.push (.binary op a b)} (.value (s.actions.size + 1) 0) a b (fun x y => some (op.eval x y)) := by
  refine ⟨[.binary op a b], ⟨rfl, by simp, rfl⟩, ?_⟩
  intro env x y size l r p policy answer rest m ok out final run
  have tail := Arithmetic.binary l r run
  refine ⟨_, ⟨by simp [size], fun h => h.push _⟩, ?_, tail⟩
  simpa [size] using Arithmetic.fresh env (op.eval x y)

end ViveProofs.Expressions
