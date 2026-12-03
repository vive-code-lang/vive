-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Operand

/-! Effects of a call on the lexical cleanup stack. A taking argument
leaves the stack before either continuation. An edit changes its current
value to the returned owner at the argument position. It retains its
position among the other duties and its original finalizer and policy. -/

namespace Vive.Compiler.Correspondence.Marked.Body

private theorem keys (stack : List (Key × Obligation)) (args : List Operand) (index : Nat) :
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

/-- All taking operands jointly transfer the innermost group.
The remaining bindings have exactly their original order. -/
theorem State.transferredPrefix (s : State) (ok : s.canPass args) :
    (identities args).Nodup ∧ moved args ≤ s.pending.length ∧
    (s.after args).pending.map Prod.fst = (s.pending.map Prod.fst).drop (moved args) := by
  simp only [canPass, Bool.and_eq_true, decide_eq_true_eq, List.length_map] at ok
  obtain ⟨⟨⟨⟨uniq,_⟩,count⟩,first⟩,last⟩ := ok
  refine ⟨uniq,count,?_⟩
  rw [s.remaining]
  let ks := s.pending.map Prod.fst
  let n := moved args
  have all : (ks.take n).filter (kept args) = [] := List.filter_eq_nil_iff.mpr fun k h => by
    have := List.all_eq_true.mp first k h
    simpa using this
  have rest : (ks.drop n).filter (kept args) = ks.drop n := List.filter_eq_self.mpr (List.all_eq_true.mp last)
  change ks.filter (kept args) = ks.drop n
  conv => lhs; rw [← List.take_append_drop n ks]
  rw [List.filter_append, all, rest, List.nil_append]

theorem State.markedOnError (s : State) (can : s.canLeave (.error e)) (live : (key,d) ∈ s.pending) :
    d.finish.isSome ∧ d.policy.isSome := by
  simpa using List.all_eq_true.mp can _ live

/-- Preparing cleanup preserves every owner value. Each has a
designated operation on this exit. -/
theorem State.terminalValues (s : State) (can : s.canLeave mode) :
    s.terminals.map Duty.owner = s.pending.map (·.2.owner) := by
  unfold State.canLeave at can
  unfold State.terminals
  generalize s.pending = xs at can ⊢
  induction xs with
  | nil => rfl
  | cons pair _ ih =>
    obtain ⟨key,d⟩ := pair
    simp only [List.all_cons,Bool.and_eq_true] at can
    obtain ⟨finish,hit⟩ := Option.isSome_iff_exists.mp can.1.1
    simpa [Obligation.terminal,hit] using ih can.2

/-- The source call is reachable only with the exact transfer
permission proved by `State.transferredPrefix`. -/
theorem ask_permitted (seen : Evaluates env ((ask target args keep copied).run s k) before stop) :
    s.canPass args := by
  by_cases pass : s.canPass args
  · exact pass
  have blocked : (ask target args keep copied).run s k = .unsupported "invalid owner transfer" := by
    simp [ask,pass]
  rw [blocked] at seen
  cases seen

/-- Taking a value into a return requires the live nominal place and
removes its identity from the pending stack. -/
theorem give_once (seen : Evaluates env ((give ty (.owner key)).run s k) before stop) :
    ∃ owner, s.pending.lookup key = some owner ∧ owner.ty = ty ∧
      key ∉ (s.remove key).pending.map Prod.fst ∧ Evaluates env (k owner.owner (s.remove key)) before stop := by
  simp only [give] at seen
  split at seen
  · cases seen
  · rename_i o hit
    split at seen
    · rename_i type_
      refine ⟨o,hit,type_,?_,seen⟩
      intro mem
      obtain ⟨p,inside,rfl⟩ := List.mem_map.mp mem
      have := (List.mem_filter.mp inside).2
      simp at this
    · cases seen

/-- All owners present at a reachable ordinary failure have an
eligible terminal and a marked policy. -/
theorem leave_permitted (seen : Evaluates env ((leave site cause (.error value)).run s k) before stop) :
    s.canLeave (.error value) ∧ before = [] ∧ stop = .cleanup site cause s.duties (.error value) := by
  simp only [leave] at seen
  split at seen
  · cases seen; exact ⟨by assumption,rfl,rfl⟩
  · cases seen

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
