-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Remove.Reader
import Vive.Core.Reference.Library.WordMap.Remove.Binding
import Vive.Core.Reference.Library.Adapter.Cases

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

def spec (f : Form) (x : KeyRequest) : Call :=
  ⟨f.args x.table x.key,x.mem,x.policy,x.table.width,f.ok (x.table.get x.key).isSome,f.output x.table x.key,x.mem⟩

def paths [DecidableEq Instr] (p : Checked) (f : Form) : Family (spec f) Bool Mark Part p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  input := Sample
  request _ x := ⟨x.table,x.valid,x.key,x.policy,x.mem⟩
  complete x := ⟨_,Sample.of x.table x.valid x.key x.policy x.mem,rfl⟩
  world _ := env
  pattern s := ⟨input f,f.ok s,out s f,0⟩
  meaning s x := by
    have h : (x.table.get x.key).isSome = s := by rw [x.lookup]; cases s <;> rfl
    simp only [Pattern.eval,inputs,outputs,spec,h]; rfl
  reader := reader p

def conforms? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (f : Form) :
    Option (Conformance p proc f) := do
  let c ← (paths p f).certify? proc
  return ⟨c.cost,fun t valid k policy m => c.executes ⟨t,valid,k,policy,m⟩⟩

end Remove

end Vive.Core.Reference.Library.WordMap
