-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Packed

/-! Compose the operator simulation through the actual expression reader.
    Old symbols remain bound while later operands allocate fresh rows. -/
namespace ViveProofs.Expressions
open Vive.Compiler.Correspondence

theorem Emits.trans (first : Emits s t a) (second : Emits t u b) : Emits s u (a ++ b) :=
  ⟨second.vars.trans first.vars, by rw [second.actionsEq, first.actionsEq, List.append_assoc],
    by simp only [List.all_append, first.pure, second.pure, Bool.true_and]⟩

theorem Advances.trans (a : Advances env mid t) (b : Advances mid next u) : Advances env next u :=
  ⟨b.size, fun h => b.holds (a.holds h)⟩

theorem Binds.emitted (binds : Binds s env vars) (emitted : Emits s t a) (next : Advances env mid t) :
    Binds t mid vars := fun h => next.holds (binds (by rwa [emitted.vars] at h))

private theorem empty : Emits s s [] := ⟨rfl, by simp, rfl⟩

private theorem unchanged (size : env.size = st.actions.size + 1) (h : Arithmetic.Holds env sym w) :
    Simulates env st [] sym (some w) := fun run => ⟨env, ⟨size, fun old => old⟩, h, run⟩

/-- On success the result of the first term is available to the second.
    On refusal the second term is skipped. -/
theorem Simulates.bind (first : Simulates env t a x result)
    (second : ∀ {mid w}, Advances env mid t → Arithmetic.Holds mid x w →
      Simulates mid u b y (f w)) :
    Simulates env u (a ++ b) y (result.bind f) := by
  intro p policy answer rest m ok out final run
  rw [List.append_assoc] at run
  cases result with
  | none => exact first run
  | some w =>
    obtain ⟨mid, advanced, value, remaining⟩ := first run
    have sim := second advanced value remaining
    change match f w with | none => _ | some z => _
    cases e : f w with
    | none => simpa only [e] using sim
    | some z =>
      rw [e] at sim
      obtain ⟨last, more, holds, ran⟩ := sim
      exact ⟨last, advanced.trans more, holds, ran⟩

theorem tree_of_operator (operator : OperatorSound op) : TreeSound op := by
  intro c e s sym st tree built
  induction tree generalizing s sym st with
  | @name token =>
    rw [Expression.expr, Expression.name] at built
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at built
    cases h : s.vars[token.text]? <;> rw [h] at built
    · cases built
    · cases built
      refine ⟨[], empty, ?_⟩
      intro env vars size binds
      rw [eval]
      exact unchanged size (binds h)
  | @literal site n =>
    rw [Expression.expr] at built
    split at built
    · cases built
      refine ⟨[], empty, ?_⟩
      intro env vars size binds
      rw [eval, if_pos (by assumption)]
      exact unchanged size rfl
    · cases built
  | @unary a token arg ih =>
    rw [Expression.expr] at built
    split at built
    · rename_i complement
      simp only [StateT.run_bind] at built
      obtain ⟨⟨x,t⟩, arg_, term⟩ := Vive.Core.Result.bind_ok built
      obtain ⟨first, prefix_, run⟩ := ih arg_
      obtain ⟨last, suffix_, finish⟩ := operator term
      refine ⟨first ++ last, prefix_.trans suffix_, ?_⟩
      intro env vars size binds
      simp only [eval,complement,↓reduceIte]
      exact Simulates.bind (run size binds) fun next val => finish next.size val rfl
    · rename_i complement
      split at built
      · rename_i valid
        simp only [pure_bind,StateT.run_bind] at built
        obtain ⟨⟨x,t⟩, arg_, term⟩ := Vive.Core.Result.bind_ok built
        obtain ⟨first, prefix_, run⟩ := ih arg_
        obtain ⟨last, suffix_, finish⟩ := operator term
        refine ⟨first ++ last, prefix_.trans suffix_, ?_⟩
        intro env vars size binds
        simp only [eval, complement, bne, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Simulates.bind (run size binds) fun next val => finish next.size rfl val
      · cases built
  | @binary a b token left right l r =>
    rw [Expression.expr] at built
    simp only [StateT.run_bind] at built
    obtain ⟨⟨x,t⟩, left_, rest⟩ := Vive.Core.Result.bind_ok built
    obtain ⟨⟨y,u⟩, right_, term⟩ := Vive.Core.Result.bind_ok rest
    obtain ⟨first, prefix_, run⟩ := l left_
    obtain ⟨mid, middle, runMore⟩ := r right_
    obtain ⟨last, suffix_, finish⟩ := operator term
    refine ⟨first ++ (mid ++ last), prefix_.trans (middle.trans suffix_), ?_⟩
    intro env vars size binds
    rw [eval]
    exact Simulates.bind (run size binds) fun next val =>
      Simulates.bind (runMore next.size (Binds.emitted binds prefix_ next)) fun more rhs =>
        finish more.size (more.holds val) rhs
  | packedUnary chosen unary width arg ih =>
    obtain ⟨x,t,left_,op_⟩ := packed_unary chosen unary width built
    obtain ⟨first, pre, run⟩ := ih left_
    obtain ⟨last, post, finish⟩ := op_
    refine ⟨first ++ last, pre.trans post, ?_⟩
    intro env vars size binds
    simp [eval, packed_name chosen, unary, width]
    exact Simulates.bind (run size binds) fun next val => finish next.size val rfl
  | packedBinary chosen binary width left right l r =>
    obtain ⟨x,t,y,u,left_,right_,op_⟩ := packed_binary chosen binary width built
    obtain ⟨first, pre, run⟩ := l left_
    obtain ⟨mid, middle, runMore⟩ := r right_
    obtain ⟨last, post, finish⟩ := op_
    refine ⟨first ++ (mid ++ last), pre.trans (middle.trans post), ?_⟩
    intro env vars size binds
    simp [eval, packed_name chosen, binary, width]
    exact Simulates.bind (run size binds) fun next val =>
      Simulates.bind (runMore next.size (Binds.emitted binds pre next)) fun more rhs =>
        finish more.size (more.holds val) rhs
  | @propagate token args mark call ih =>
    have direct : (Expression.expr c (.call token args)).run s = .ok (sym, st) := by
      simpa only [Expression.expr] using built
    obtain ⟨actions, emitted, run⟩ := ih direct
    refine ⟨actions, emitted, ?_⟩
    intro env vars size binds
    rw [eval]
    exact run size binds

end ViveProofs.Expressions
