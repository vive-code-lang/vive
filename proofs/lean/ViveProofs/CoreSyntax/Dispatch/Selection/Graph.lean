-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import ViveProofs.CoreSyntax.Dispatch.Binding

/-! Shape of an indexed call in a checked graph. PCs can move
    during elaboration. Each equality test binds its own successor
    and its own call site. Source names determine the argument order
    and all outgoing edges. -/
namespace ViveProofs.CoreSyntax.Dispatch.Selection
open Vive.Core
open Vive.Source (Dispatch)

structure Flow where
  tag : Nat
  args : List Nat
  ok : Nat
  err : Nat
  invalid : Nat
  deriving DecidableEq, Repr

def Invokes (q : CheckedProc) (f : Flow) (pc : Nat) (target : String) :=
  ∃ params, q.code[pc]? = some (.step (.call target params f.args []) f.ok f.err)

inductive Chain (q : CheckedProc) (f : Flow) : Nat → List String → Nat → Prop where
  | miss : Chain q f i [] f.invalid
  | target {arm next pc : Nat} (cmp : q.code[pc]? = some (.step (.cmp .eq (.reg f.tag) (.lit value)) arm next))
      (literal : value.toNat = i) (call : Invokes q f arm target) (rest : Chain q f (i+1) targets next) :
      Chain q f i (target :: targets) pc

def slot (q : CheckedProc) (i : Nat) := q.decl.slots[i]?.map (·.name)

def invalid : Dispatch.Transfer → String
  | .call _ _ no bad => bad.getD no
  | .tail miss => miss

def Supplied (q : CheckedProc) (args : List Nat) (words : List String) := args.map (slot q) = (operands words).map some

def Bound (q : CheckedProc) (f : Flow) (d : Dispatch) :=
  slot q f.tag = some d.tag ∧ q.decl.labels.lookup (invalid d.transfer) = some f.invalid ∧
    match d.transfer with
    | .call args yes no _ => Supplied q f.args args ∧ q.decl.labels.lookup yes = some f.ok ∧ q.decl.labels.lookup no = some f.err
    | .tail _ => f.args = List.range f.args.length ∧ f.args.length ≤ q.decl.args.length ∧
        q.code[f.ok]? = some (.ret true) ∧ q.code[f.err]? = some (.ret false)

structure Layout (q : CheckedProc) (f : Flow) (d : Dispatch) (entry first : Nat) : Prop where
  start : q.code[entry]? = some (.jump first)
  bound : Bound q f d
  targets : Chain q f 0 d.targets first

theorem Supplied.argument {j : Nat} (h : Supplied q args ws) (hit : (operands ws)[j]? = some name) :
    ∃ i, args[j]? = some i ∧ slot q i = some name := by
  have eq := congrArg (fun names => names[j]?) h
  simp only [List.getElem?_map,hit,Option.map_some] at eq
  exact Option.map_eq_some'.mp eq

end ViveProofs.CoreSyntax.Dispatch.Selection
