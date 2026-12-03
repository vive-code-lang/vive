-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Intervals.History

/-! Trace partitioning for loops with early exits. Each incoming
    backedge is grouped by the unsigned range of the watched operand.
    A partition keeps that identity until the next backedge. -/
namespace Vive.Compiler.Optimization.Intervals.Partition
open Core Reference
abbrev Cases := List (Nat × Row)
abbrev Table := Array (Option Cases)

private def insert (pc dst : Nat) (p : Nat × Row) : Cases → Cases
  | [] => [p]
  | q :: rest =>
    if p.1 == q.1 then (p.1,Intervals.merge pc dst q.2 p.2) :: rest
    else q :: insert pc dst p rest

def merge (pc dst : Nat) (old new : Cases) := new.foldr (insert pc dst) old

def covers (stored incoming : Cases) :=
  incoming.all fun a => stored.any fun b => join b.2 a.2 == b.2

def Contains (cases_ : Cases) (s : Slots) := ∃ p ∈ cases_, Holds p.2 s

theorem covered {incoming : Cases} (valid : Contains incoming s) (test : covers stored incoming) : Contains stored s := by
  obtain ⟨p,mp,h⟩ := valid
  obtain ⟨q,mq,t⟩ := List.any_eq_true.mp (List.all_eq_true.mp test p mp)
  exact ⟨q,mq,merged t h⟩

def phase (x : Arg) (pc dst old : Nat) (row : Row) :=
  if dst ≤ pc then StoredWord.loopBound (bound row x).high.toNat else old

def next (q : CheckedProc) (x : Arg) (pc : Nat) (cases_ : Cases) : List (Nat × Cases) :=
  cases_.flatMap fun p =>
    (advance (Thunk.pure {}) q pc p.2).map fun (dst,r) => (dst,[(phase x pc dst p.1 r,r)])

theorem moved (h : Contains old s) (step : CallFrame.SizedStep {} q policy pc s j t) :
    ∃ fs, (j,fs) ∈ next q x pc old ∧ Contains fs t := by
  obtain ⟨p,mp,v⟩ := h
  obtain ⟨r,hit,h⟩ := transition (plan := Thunk.pure {}) v step.1
  exact ⟨_,List.mem_flatMap.mpr ⟨p,mp,List.mem_map.mpr ⟨(j,r),hit,rfl⟩⟩,_,List.mem_cons_self,h⟩

def solve (q : CheckedProc) (x : Arg) : Option Table :=
  let initial := [(0,[])]
  let transfer := next q x
  (Analysis.iterate q.code.size initial merge transfer).2.filter (Analysis.closedBy covers initial transfer)

theorem reached (solved : solve q x = some table) (history : Provider.History g policy grant q initial pc s) :
    ∃ cases_, table[pc]?.join = some cases_ ∧ Contains cases_ s := by
  have visit := CallFrame.suppliedSizedVisit (plan := {}) (p := g) (by simp [CallFrame.validates,CallFrame.closed]) history
  exact Analysis.closedBy_facts_at_visit (meaning := fun _ => Contains)
    (Option.filter_eq_some.mp solved).2 ⟨_,List.mem_cons_self,empty _⟩
    (fun e v => covered v e) (fun v e => moved v e) visit

/-- Every reachable case at the requested PC satisfies the predicate. -/
def test (table : Option Table) (pc : Nat) (pred : Row → Bool) :=
  table.any fun t => (t[pc]?.join.getD []).all fun p => pred p.2

theorem tested (ok : test (solve q x) pc pred) (history : Provider.History g policy grant q initial pc s) :
    ∃ r, Holds r s ∧ pred r := by
  cases found : solve q x
  · simp [test,found] at ok
  · obtain ⟨_,loc,⟨p,mp,h⟩⟩ := reached found history
    simp only [test,found,Option.any_some,loc,Option.getD_some] at ok
    exact ⟨p.2,h,List.all_eq_true.mp ok p mp⟩

end Vive.Compiler.Optimization.Intervals.Partition
