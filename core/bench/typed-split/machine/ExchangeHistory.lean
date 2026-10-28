import ExchangeMachine
import Init.Data.List.Nat.Perm

/-! Custody across a finite sequence of actual generated child-worker calls. -/
namespace TypedSplit.ExchangeHistory
open Vive.Values Vive.Values.Reference Vive.Values.Reference.Machine MachineWorker

structure Custody where
  cells : Array Value
  replacements : List Value
  memory : Memory

def Custody.values (s : Custody) : List Value := s.replacements ++ s.cells.toList

/-- The caller supplies one existing replacement slot. The other caller slots
    retain their order. The worker's full returned registers determine the new
    backing, replacement, status and memory. The scratch register may differ. -/
inductive Step (p : Checked) (policy : RunPolicy) (worker : CheckedProc) : Custody → Custody → Prop where
  | observed (cells changed : Array Value) (front back : List Value) (incoming displaced : Value)
      (before after : Memory) (cap fuel : Nat) (first count index size : UInt64)
      (status : Bool) (scratch : Option Value) (extent : size.toNat = cells.size)
      (fits : first.toNat + count.toNat ≤ size.toNat)
      (run : exec p policy (fuel+4) (frame worker (arguments cap cells first count index incoming)) [] before =
        .ok (.returned status (registers cap changed first count index displaced scratch), after)) :
      Step p policy worker ⟨cells, front ++ incoming :: back, before⟩
        ⟨changed, front ++ displaced :: back, after⟩

private theorem returned_fields {cells changed : Array Value} {x y : Value} {s t : Option Value}
    {a b : Bool} {m n : Memory} {cap : Nat} {first count index : UInt64}
    (h : (Except.ok (.returned a (registers cap cells first count index x s), m) : Result (Stop × Memory)) =
      .ok (.returned b (registers cap changed first count index y t), n)) :
    cells = changed ∧ x = y ∧ m = n := by
  have both := Prod.mk.inj (Except.ok.inj h)
  have regs := (Stop.returned.inj both.1).2
  have root := congrArg (fun slots : Slots => slots[0]?) regs
  have item := congrArg (fun slots : Slots => slots[4]?) regs
  change some (some (Value.buffer cap cells)) = some (some (Value.buffer cap changed)) at root
  change some (some x) = some (some y) at item
  exact ⟨(Value.buffer.inj (Option.some.inj (Option.some.inj root))).2,
    Option.some.inj (Option.some.inj item), both.2⟩

private theorem swap_inventory (cells : Array Value) (i : Nat) (x : Value) (inside : i < cells.size) :
    (cells[i] :: (cells.set i x).toList).Perm (x :: cells.toList) := by
  have h : i+1 < (x :: cells.toList).length := by simpa using inside
  have swap := List.set_set_perm (as := x :: cells.toList) (i := 0) (j := i+1) (by simp) h
  simpa using swap

private theorem with_other_slots (front back : List Value) {old new : Array Value} {x y : Value}
    (h : (y :: new.toList).Perm (x :: old.toList)) :
    ((front ++ y :: back) ++ new.toList).Perm ((front ++ x :: back) ++ old.toList) := by
  simp only [List.append_assoc, List.cons_append]
  exact (List.perm_middle.symm.trans ((h.append_left back).trans List.perm_middle)).append_left front

variable {p : Checked} {policy : RunPolicy} {worker : CheckedProc} {s t : Custody}

/-- Every valid incoming descriptor with a live replacement has a represented
    ordinary return. An out-of-range child index takes the refusal edge. -/
theorem call_has_step (body : Body worker.code.toList) (oneLocal : worker.decl.locals.length = 1)
    (cells : Array Value) (front back : List Value) (incoming : Value) (before : Memory)
    (cap fuel : Nat) (first count index size : UInt64) (extent : size.toNat = cells.size)
    (fits : first.toNat + count.toNat ≤ size.toNat) :
    ∃ changed displaced scratch,
      exec p policy (fuel+4) (frame worker (arguments cap cells first count index incoming)) [] before =
        .ok (.returned (decide (index < count)) (registers cap changed first count index displaced scratch), before) ∧
      Step p policy worker ⟨cells, front ++ incoming :: back, before⟩
        ⟨changed, front ++ displaced :: back, before⟩ := by
  by_cases inside : index < count
  · have run := accepted p policy worker body oneLocal [] before cap cells first count index size incoming extent fits inside fuel
    dsimp only [afterReturn] at run
    exact ⟨_, _, _, by simpa [inside] using run,
      .observed cells _ front back incoming _ before _ cap fuel first count index size true _ extent fits run⟩
  · have run := refused p policy worker body oneLocal [] before cap cells first count index incoming inside (fuel+2)
    dsimp only [afterReturn] at run
    exact ⟨_, _, _, by simpa [inside] using run,
      .observed cells _ front back incoming _ before _ cap fuel first count index size false _ extent fits run⟩

/-- On an admitted child extent, an ordinary return preserves the exact multiset
    of caller-held values, backing length and allocator state, even on refusal. -/
theorem step_preserves (body : Body worker.code.toList) (oneLocal : worker.decl.locals.length = 1)
    (step : Step p policy worker s t) :
    t.cells.size = s.cells.size ∧ t.memory = s.memory ∧ t.values.Perm s.values := by
  cases step with
  | observed cells changed front back x y before after cap fuel first count index size status scratch extent fits run =>
    change changed.size = cells.size ∧ after = before ∧
      ((front ++ y :: back) ++ changed.toList).Perm ((front ++ x :: back) ++ cells.toList)
    by_cases localIndex : index < count
    · have reached := accepted p policy worker body oneLocal [] before cap cells first count index size x extent fits localIndex fuel
      dsimp only [afterReturn] at reached
      obtain ⟨hc, hi, hm⟩ := returned_fields (reached.symm.trans run)
      rw [← hc, ← hi, ← hm]
      exact ⟨Array.size_set _, rfl, with_other_slots front back (swap_inventory cells _ x _)⟩
    · have reached := refused p policy worker body oneLocal [] before cap cells first count index x localIndex (fuel+2)
      dsimp only [afterReturn] at reached
      obtain ⟨hc, hi, hm⟩ := returned_fields (reached.symm.trans run)
      rw [← hc, ← hi, ← hm]
      exact ⟨rfl, rfl, .refl _⟩

/-- The sequence may visit either child, use any caller replacement and stop
    after any prefix. Each recorded step comes from `Reference.Machine.exec`. -/
theorem history_preserves (body : Body worker.code.toList) (oneLocal : worker.decl.locals.length = 1)
    (history : s = t ∨ Relation.TransGen (Step p policy worker) s t) :
    t.cells.size = s.cells.size ∧ t.memory = s.memory ∧ t.values.Perm s.values := by
  rcases history with rfl | steps
  · exact ⟨rfl, rfl, .refl _⟩
  · induction steps with
    | single step => exact step_preserves body oneLocal step
    | tail _ step ih =>
      obtain ⟨size, memory, values⟩ := step_preserves body oneLocal step
      exact ⟨size.trans ih.1, memory.trans ih.2.1, values.trans ih.2.2⟩

/-- A record, buffer or foreign token may contribute any list of obligations.
    Projection preserves their multiplicities without comparing runtime values. -/
theorem obligations_preserved (owners : Value → List α) (body : Body worker.code.toList)
    (oneLocal : worker.decl.locals.length = 1)
    (history : s = t ∨ Relation.TransGen (Step p policy worker) s t) :
    (t.values.flatMap owners).Perm (s.values.flatMap owners) :=
  (history_preserves body oneLocal history).2.2.flatMap_right owners

end TypedSplit.ExchangeHistory
