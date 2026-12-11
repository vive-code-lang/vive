-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine.Take
import Vive.Core.Reference.FiniteWorker

/-! Recognize a local fold that consumes its owning word buffer. Each lap is
    an actual take, binary operation, drop and backedge. The number of words
    determines the work; the worker performs no provider interaction here. -/
namespace Vive.Core.FiniteWorker.WordDrain

open Reference Reference.Machine

/-- The checked instructions can be anywhere in the worker and use any word
    binary operation. The refusal target must leave the loop. -/
structure Plan (q : CheckedProc) (startPC : Nat) where
  buf : Nat
  item : Nat
  acc : Nat
  foldPC : Nat
  dropPC : Nat
  backPC : Nat
  exitPC : Nat
  op : Bin
  take : q.code[startPC]? = some (.step (.take buf item) foldPC exitPC)
  fold : ∃ no, q.code[foldPC]? = some (.step (.bin op acc (.reg acc) (.reg item)) dropPC no)
  drop : ∃ no, q.code[dropPC]? = some (.step (.drop item) backPC no)
  back : q.code[backPC]? = some (.jump startPC)
  distinct : buf ≠ item ∧ buf ≠ acc ∧ item ≠ acc
  exits : exitPC ∉ [startPC, foldPC, dropPC, backPC]

/-- Recognition returns the actual instruction equalities used by the proof. -/
def recognize (q : CheckedProc) (startPC : Nat) : Option (Plan q startPC) := do
  let ⟨.step (.take buf item) foldPC exitPC, t⟩ ← q.code[startPC]?.attach | none
  let ⟨.step (.bin op acc (.reg a) (.reg b)) dropPC noFold, f⟩ ← q.code[foldPC]?.attach | none
  let ⟨.step (.drop j) backPC noDrop, d⟩ ← q.code[dropPC]?.attach | none
  let ⟨.jump dst, k⟩ ← q.code[backPC]?.attach | none
  if fits : (a = acc ∧ b = item ∧ j = item ∧ dst = startPC) ∧
      (buf ≠ item ∧ buf ≠ acc ∧ item ≠ acc) ∧ exitPC ∉ [startPC, foldPC, dropPC, backPC] then
    let ⟨⟨left, right, consumed, target⟩, distinct, exits⟩ := fits
    return ⟨buf, item, acc, foldPC, dropPC, backPC, exitPC, op, Option.mem_def.mp t,
      ⟨noFold, by simpa only [left, right] using Option.mem_def.mp f⟩,
      ⟨noDrop, by simpa only [consumed] using Option.mem_def.mp d⟩,
      by simpa only [target] using Option.mem_def.mp k, distinct, exits⟩
  else none

/-- The source buffer is stored in the reverse of its pop order. -/
def packet : List UInt64 → Array Value
  | [] => #[]
  | word :: rest => (packet rest).push (.word word)

theorem packet_order (ws : List UInt64) : (packet ws).toList = ws.reverse.map Value.word := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [packet, ih, List.reverse_cons]

structure Locals (plan : Plan q startPC) (slots : Slots) (cap : Nat) (words : List UInt64) (accum : UInt64) : Prop where
  buffer : slots[plan.buf]? = some (some (.buffer cap (packet words)))
  vacant : slots[plan.item]? = some none
  scalar : slots[plan.acc]? = some (some (.word accum))

/-- Values in every other slot, including live resource owners, remain
    exactly the same across the local fold. -/
def Plan.Preserves (plan : Plan q startPC) (before after : Slots) : Prop :=
  ∀ i, i ∉ [plan.buf, plan.item, plan.acc] → after[i]? = before[i]?

private theorem get_other (slots : Slots) (neq : i ≠ j) (value : Option Value) :
    (slots.set! i value)[j]? = slots[j]? := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne neq]

private theorem get_here (slots : Slots) (inside : i < slots.size) (value : Option Value) :
    (slots.set! i value)[i]? = some value := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, inside]

private theorem bin_step (f : Frame) (stack : List Continuation)
    (site : f.proc.code[f.pc]? = some (.step (.bin op acc (.reg acc) (.reg item)) yes no))
    (a : f.slots[acc]? = some (some (.word left))) (b : f.slots[item]? = some (some (.word right))) :
    advance p policy f stack mem = .ok (.next
      {f with pc := yes, slots := f.slots.set! acc (some (.word (op.eval left right)))} stack mem) := by
  simp [advance, site, runOp, readArg, liveAt, a, b, bind, Except.bind, pure, Except.pure]

private theorem drop_step (f : Frame) (stack : List Continuation)
    (site : f.proc.code[f.pc]? = some (.step (.drop item) yes no))
    (b : f.slots[item]? = some (some (.word w))) :
    advance p policy f stack mem = .ok (.next {f with pc := yes, slots := f.slots.set! item none} stack mem) := by
  simp [advance, site, runOp, liveAt, release, b, bind, Except.bind, pure, Except.pure]

private theorem jump_step (f : Frame) (stack : List Continuation) (site : f.proc.code[f.pc]? = some (.jump dst)) :
    advance p policy f stack mem = .ok (.next {f with pc := dst} stack mem) := by
  simp [advance, site, pure, Except.pure]

private theorem one_lap (plan : Plan q startPC) (inputs : Locals plan slots cap (w :: ws) a)
    (prior : History p leaf policy start n events ⟨⟨q, startPC, slots⟩, stack, mem⟩) :
    ∃ out, Locals plan out cap ws (plan.op.eval a w) ∧ plan.Preserves slots out ∧
      History p leaf policy start (n + 4) events ⟨⟨q, startPC, out⟩, stack, mem⟩ := by
  obtain ⟨bi, ba, ia⟩ := plan.distinct
  obtain ⟨validBuf, _⟩ := Array.getElem?_eq_some_iff.mp inputs.buffer
  obtain ⟨validItem, _⟩ := Array.getElem?_eq_some_iff.mp inputs.vacant
  obtain ⟨validAcc, _⟩ := Array.getElem?_eq_some_iff.mp inputs.scalar
  let popped := slots.set! plan.buf (some (.buffer cap (packet ws)))
  let loaded := popped.set! plan.item (some (.word w))
  let reduced := loaded.set! plan.acc (some (.word (plan.op.eval a w)))
  let out := reduced.set! plan.item none
  have held : liveAt slots plan.buf = .ok (.buffer cap (packet (w :: ws))) := by
    simp [liveAt, inputs.buffer]
  have t : advance p policy ⟨q, startPC, slots⟩ stack mem =
      .ok (.next ⟨q, plan.foldPC, loaded⟩ stack mem) := by
    simpa [packet, popped, loaded] using
      take_at (p := p) (policy := policy) (mem := mem) ⟨q, startPC, slots⟩ stack plan.take held
  obtain ⟨noFold, foldCode⟩ := plan.fold
  obtain ⟨noDrop, dropCode⟩ := plan.drop
  have readAcc : loaded[plan.acc]? = some (some (.word a)) := by
    change (popped.set! plan.item _)[plan.acc]? = _
    rw [get_other popped ia, get_other slots ba]
    exact inputs.scalar
  have readItem : loaded[plan.item]? = some (some (.word w)) := by
    apply get_here
    simpa [popped, Array.set!_eq_setIfInBounds] using validItem
  have f : advance p policy ⟨q, plan.foldPC, loaded⟩ stack mem =
      .ok (.next ⟨q, plan.dropPC, reduced⟩ stack mem) :=
    bin_step _ stack foldCode readAcc readItem
  have itemKept : reduced[plan.item]? = some (some (.word w)) := by
    change (loaded.set! plan.acc _)[plan.item]? = _
    rw [get_other loaded ia.symm]
    exact readItem
  have d : advance p policy ⟨q, plan.dropPC, reduced⟩ stack mem =
      .ok (.next ⟨q, plan.backPC, out⟩ stack mem) := drop_step _ stack dropCode itemKept
  have j : advance p policy ⟨q, plan.backPC, out⟩ stack mem =
      .ok (.next ⟨q, startPC, out⟩ stack mem) := jump_step _ stack plan.back
  refine ⟨out, ⟨?_, ?_, ?_⟩, ?_, (((prior.ordinary t).ordinary f).ordinary d).ordinary j⟩
  · change (reduced.set! plan.item none)[plan.buf]? = _
    rw [get_other reduced bi.symm, get_other loaded ba.symm, get_other popped bi.symm, get_here slots validBuf]
  · apply get_here
    simpa [reduced, loaded, popped, Array.set!_eq_setIfInBounds] using validItem
  · change (reduced.set! plan.item none)[plan.acc]? = _
    rw [get_other _ ia]
    apply get_here
    simpa [loaded, popped, Array.set!_eq_setIfInBounds] using validAcc
  · intro i outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    change (reduced.set! plan.item none)[i]? = _
    rw [get_other reduced (Ne.symm outside.2.1), get_other loaded (Ne.symm outside.2.2),
      get_other popped (Ne.symm outside.2.1), get_other slots (Ne.symm outside.1)]

/-- From any real machine prefix, this local fold exits after exactly four
    ordinary steps per live word and the final empty take. It preserves the
    other slots, memory and call stack and appends no event to the worker history. -/
theorem complete (plan : Plan q startPC) (inputs : Locals plan slots cap ws a)
    (prior : History p leaf policy start n events ⟨⟨q, startPC, slots⟩, stack, mem⟩) :
    ∃ out, Locals plan out cap [] (ws.foldl plan.op.eval a) ∧ plan.Preserves slots out ∧
      History p leaf policy start (n + 4 * ws.length + 1) events ⟨⟨q, plan.exitPC, out⟩, stack, mem⟩ := by
  induction ws generalizing slots n a with
  | nil =>
    have held : liveAt slots plan.buf = .ok (.buffer cap #[]) := by simp [liveAt, inputs.buffer, packet]
    have doneStep : advance p policy ⟨q, startPC, slots⟩ stack mem =
        .ok (.next ⟨q, plan.exitPC, slots⟩ stack mem) := by
      simpa using take_at (p := p) (policy := policy) (mem := mem) ⟨q, startPC, slots⟩ stack plan.take held
    exact ⟨slots, inputs, fun _ _ => rfl, by simpa using prior.ordinary doneStep⟩
  | cons w ws ih =>
    obtain ⟨next, shorter, first, lap⟩ := one_lap plan inputs prior
    obtain ⟨out, finish, later, history⟩ := ih shorter lap
    refine ⟨out, finish, fun i outside => (later i outside).trans (first i outside), ?_⟩
    have count : n + 4 * (w :: ws).length + 1 = n + 4 + 4 * ws.length + 1 := by
      simp only [List.length_cons, Nat.mul_succ]
      omega
    rw [count]
    exact history

/-- The existing instruction-budget API cannot certify an execution whose
    ordinary local work alone reaches that budget, even when it terminates.
    Its bound and the input-dependent bound above measure different things. -/
theorem beyond_budget {α : Type} [DecidableEq α] {leaf : CheckedProc → Option α} {start : State} {events : List α}
    (plan : Plan q startPC) (inputs : Locals plan slots cap ws a)
    (entry : start.cursor = ⟨root, 0, []⟩)
    (prior : History p leaf policy start n events ⟨⟨q, startPC, slots⟩, stack, mem⟩)
    (exhausted : fuel ≤ n + 4 * ws.length + 1) : infer p leaf fuel root = none := by
  obtain ⟨_, _, _, run⟩ := complete plan inputs prior
  cases decision : infer p leaf fuel root with
  | none => rfl
  | some _ => exact False.elim (Nat.not_lt_of_ge exhausted (history_bound decision entry run))

end Vive.Core.FiniteWorker.WordDrain
