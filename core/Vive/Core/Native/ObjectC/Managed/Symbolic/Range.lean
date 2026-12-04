-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Symbolic.Transition
import Vive.C.Objects.Managed.Symbolic.Range

namespace Vive.Core.Native.ObjectC.Managed.Symbolic
open Reference
open C.Objects.Managed.Symbolic (Env Above)

open C.Objects.Managed (Tree Output)
open C.Objects.Managed.Symbolic (Through inputEnv)

def finish : State → Option Final
  | .current .. => none
  | .done f => some f

def fill (e : Env) (x : Final) : Source.Final := (x.1,slots e x.2.1,x.2.2)

theorem finished (s : State) : Source.finish (make e s) = (finish s).map (fill e) := by
  cases s
  · rfl
  · rename_i x; rcases x with ⟨ok,v,m⟩; rfl

private def concreteOut (depth : Nat) (get : Option (Option Value)) (ok : Bool) (m : Memory) : Option Output :=
  match get with
  | some none => if ok then none else some ⟨none,m.attempts,m.held⟩
  | some (some v) => do
    let x ← Source.read depth v
    if ok then return ⟨some x.val,m.attempts,m.held⟩ else none
  | none => none

private theorem seen : (Source.report depth i raw).map Subtype.val =
    concreteOut depth raw.2.1[i]? raw.1 raw.2.2 := by
  unfold Source.report
  split <;> rename_i h
  · simp [concreteOut,h]
  · by_cases ok : raw.1 = true <;> simp [concreteOut,h,ok]
  · rename_i v
    cases got : Source.read depth v <;> by_cases ok : raw.1 = true <;> simp [concreteOut,h,ok,got]

def ready (vs : Template) (i : Nat) := !(vs[i]? matches some (.word (.ref _)))

private theorem same (ok : ready vs i) : (slots e vs)[i]? = (slots f vs)[i]? := by
  simp only [slots,Library.Adapter.Env.slots,Array.getElem?_map]
  unfold ready at ok
  cases h : vs[i]? with
  | none => rfl
  | some x =>
    rw [h] at ok
    cases x <;> try rfl
    rename_i n
    cases n <;> first | rfl | contradiction

def observed (depth : Nat) (raw : Source.Final) := (Source.report depth 1 raw).map Subtype.val

def report (n : Nat) (raw : Final) :=
  if ready raw.2.1 1 then observed n (fill (fun _ => 0) raw) else none

theorem reports (raw : Final) : Through id (report n raw) (observed n (fill e raw)) := by
  unfold report
  split
  · rename_i ok
    simp only [observed,seen,fill,same (e:=e) (f:=fun _ => 0) ok]
    exact Through.refl
  · exact Through.failed

def initial : Template := #[.word (.ref 0),.vacant]

theorem parameters : slots (inputEnv n) initial = Source.args [n] := by
  simp [slots,Library.Adapter.Env.slots,initial,Source.args,Library.Adapter.Env.value,Library.Adapter.Env.number,world,inputEnv]

def start (q : CheckedProc) (m : Memory) := (enter q initial).map fun f => State.current f [] m

theorem begins (x : UInt64) : Through (make (inputEnv x)) (start q m) (some (.next (Machine.frame q (Source.args [x])) [] m)) := by
  intro z h
  obtain ⟨f,go,rfl⟩ := Option.map_eq_some'.mp h
  simp only [make,entered go,parameters,List.map_nil]

def program (cut : Nat) (p : Checked) (q : CheckedProc) (m : Memory) (fuel : Nat) : Tree Output :=
  (C.Objects.Managed.explore (step cut p) finish fuel (start q m)).observe (report fuel)

/-- For every possible concrete input in the interval the original
    machine takes every allocation decision in the symbolic tree and
    returns the associated data and credit inventory. -/
theorem runs (x : UInt64) (band : cut ≤ x.toNat) (h : (program cut p q m fuel).complete) :
    Source.program p q [x] m fuel = program cut p q m fuel :=
  C.Objects.Managed.Symbolic.transfer finished (aligned (e:=inputEnv x) (fun _ => band)) reports (begins x) h

end Vive.Core.Native.ObjectC.Managed.Symbolic
