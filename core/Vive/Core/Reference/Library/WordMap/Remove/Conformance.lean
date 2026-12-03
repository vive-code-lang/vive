-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Reader
import Vive.Core.Reference.Library.WordMap.Remove.Binding

/-! Check the provider and public conventions for removal. The provider
    returns two fresh words on its success edge. The Surface entry
    encodes success or a miss as a tagged outcome. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Remove

open Adapter

inductive Form where
  | public_ (q : Operation)
  | provider (borrowed : Bool)

def providerResult (t : Table) (k : UInt64) (b : Bool) :=
  #[some (result t k).owner,some (Binding.query b k),
    (t.get k).map (fun _ => Value.word k),(t.get k).map Value.word]

def Form.args (t : Table) (k : UInt64) : Form → Slots
  | .public_ op => Remove.args op t k
  | .provider loan => Binding.values t loan k

def Form.output (t : Table) (k : UInt64) : Form → Slots
  | .public_ op => Remove.output op t k
  | .provider loan => providerResult t k loan

def Form.ok (found : Bool) : Form → Bool
  | .public_ _ => true
  | .provider _ => found

structure Conformance (p : Checked) (proc : CheckedProc) (form : Form) where
  cost : Cost
  executes : ∀ (t : Table), t.Valid → ∀ k policy m,
    Returns p policy (cost.bound t.width) (Machine.frame proc (form.args t k)) m
      (form.ok (t.get k).isSome) (form.output t k) m

private def needle (b : Bool) : Slot := if b then keyRef else reg .key
private def input : Form → Frame
  | .public_ op => if op.pair then #[map false,reg .key,.vacant,.vacant,.vacant] else #[map false,reg .key,.vacant,.vacant]
  | .provider b => #[map false,needle b,.vacant,.vacant]

private def out (s : Bool) : Form → Frame
  | .public_ op =>
    let tag := lit (if s then 0 else 1)
    let stored := if s then reg .key else lit 0
    let value := if s then reg .value else lit 0
    if op.pair then #[map s,reg .key,tag,stored,value] else #[map s,reg .key,tag,value]
  | .provider b => if s then #[map s,needle b,reg .key,reg .value] else #[map s,needle b,.vacant,.vacant]

private theorem inputs (x : Sample s) (f : Form) : (env x).slots (input f) = f.args x.table x.key := by
  cases f with
  | public_ op => cases op <;> rfl
  | provider b => cases b <;> rfl

private theorem outputs (x : Sample s) (f : Form) : (env x).slots (out s f) = f.output x.table x.key := by
  have m := physical x
  cases f with
  | public_ op =>
    unfold Form.output output
    rw [←m,x.lookup]
    cases op <;> cases s <;> rfl
  | provider b =>
    unfold Form.output providerResult
    rw [←m,x.lookup]
    cases b <;> cases s <;> rfl

private def Correct (p : Checked) (proc : CheckedProc) (f : Form) (s : Bool) (n fuel : Nat) :=
  ∀ x : Sample s, x.table.width = n →
    Returns p x.policy fuel (Machine.frame proc (f.args x.table x.key)) x.mem
      (f.ok (x.table.get x.key).isSome) (f.output x.table x.key) x.mem

private def validate [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (f : Form) (s : Bool) :
    Option (Plan (Correct p proc f s)) := do
  let cert ← (reader p s).check proc (input f) (out s f) (f.ok s)
  return ⟨cert.cost,fun _ _ bound x same => by
    rw [←same] at bound
    have run := (cert.executes x).extend bound
    have found : (x.table.get x.key).isSome = s := by rw [x.lookup]; cases s <;> rfl
    rw [entry,inputs,outputs] at run
    rw [found]
    exact run⟩

def conforms? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (f : Form) :
    Option (Conformance p proc f) := do
  let plan ← Plan.partition [false,true] (fun i => by cases i <;> decide) (validate p proc f)
  return ⟨plan.cost,fun t valid k policy m =>
    plan.proves _ _ (Nat.le_refl _) _ (Sample.of t valid k policy m) rfl⟩

end Remove

end Vive.Core.Reference.Library.WordMap
