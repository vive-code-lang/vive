-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.State

/-! Effects of a call on the lexical cleanup stack. A taking argument
leaves the stack before either continuation. An edit changes its current
value to the returned owner at the argument position. It retains its
position among the other duties and its original finalizer and policy. -/

namespace Vive.Compiler.Correspondence.Marked.Body

def kept (args : List Operand) (key : Key) :=
  match args.find? (·.key == some key) with
  | some {mode := .take, ..} => false
  | _ => true

private theorem keys (stack : List (Key × Duty)) (args : List Operand) (index : Nat) :
    (stack.filterMap (transfer index args)).map Prod.fst = (stack.map Prod.fst).filter (kept args) := by
  induction stack with
  | nil => rfl
  | cons pair tail ih =>
    cases hit : args.find? (·.key == some pair.1) with
    | none => simp [transfer, kept, hit, ih]
    | some a =>
      obtain ⟨b, mode, k, _, _⟩ := a
      cases mode <;> simp [transfer, kept, hit, ih]

/-- The call preserves the acquisition order of every surviving binding. -/
theorem State.remaining (s : State) (args : List Operand) :
    (s.after args).pending.map Prod.fst = (s.pending.map Prod.fst).filter (kept args) :=
  keys s.pending args s.index

theorem State.taken (s : State) (found : args.find? (·.key == some key) = some op) (take : op.mode = .take) :
    key ∉ (s.after args).pending.map Prod.fst := by
  rw [s.remaining]
  intro live
  have holds := (List.mem_filter.mp live).2
  obtain ⟨b, mode, k, _, _⟩ := op
  cases take
  simp [kept, found] at holds

theorem State.edited (s : State) (live : (key, d) ∈ s.pending)
    (found : args.find? (·.key == some key) = some op) (edit : op.mode = .edit)
    (replyAt : env.calls[s.index]? = some reply) :
    ∃ next, (key, next) ∈ (s.after args).pending ∧ next.owner.value env = reply.returned[op.actual.slot]! ∧
      next.finish = d.finish ∧ next.policy = d.policy := by
  refine ⟨{d with owner := .reply s.index op.actual.slot}, ?_, by simp [Atom.value, replyAt], rfl, rfl⟩
  apply List.mem_filterMap.mpr
  obtain ⟨b, mode, k, _, _⟩ := op
  cases edit
  exact ⟨_, live, by simp [transfer, found]⟩

theorem State.unpassed (s : State) (live : (key, d) ∈ s.pending)
    (absent : args.find? (·.key == some key) = none) :
    (key, d) ∈ (s.after args).pending :=
  List.mem_filterMap.mpr ⟨_, live, by simp [transfer, absent]⟩

end Vive.Compiler.Correspondence.Marked.Body
