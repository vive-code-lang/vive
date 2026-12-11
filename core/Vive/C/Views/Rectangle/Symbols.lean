-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Syntax
import Vive.C.Views.Mapping.Formula

/-! Propagate point expressions from the two loop coordinates.
    Each read must come from the protected input. A point can
    publish a byte to its one output address. -/
namespace Vive.C.Views.Rectangle
open Scalar (Expr Place)
open Mapping.Facts (Input Formula)

def Linear.add (a b : Linear) : Linear := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def Linear.scale (a : Linear) (k : Nat) : Linear := ⟨a.x*k,a.y*k,a.z*k⟩
def Linear.constant (k : Nat) : Linear := ⟨0,0,k⟩

inductive Atom where
  | value (a : Linear)
  | masked (a : Linear) (k : UInt64)
  | sample
  deriving DecidableEq, Repr

def row := Atom.value ⟨1,0,0⟩
def col := Atom.value ⟨0,1,0⟩
def next := Atom.value ⟨0,1,1⟩

abbrev Env := List (Nat × Atom)

def operand (vars : Vars) (env : Env) (x : Input) := match x with
  | .literal k => some (Atom.value (.constant k.toNat))
  | .cell v => (word? vars v).bind env.lookup

def binary : Core.IR.Bin → Atom → Atom → Option Atom
  | .add,.value a,.value b => some (.value (a.add b))
  | .mul,.value a,.value ⟨0,0,k⟩ => some (.value (a.scale k))
  | .band,.value a,.value ⟨0,0,k⟩ => some (.masked a k.toUInt64)
  | _,_,_ => none

def infer (vars : Vars) (env : Env) : Formula → Option Atom
  | .read x => operand vars env x
  | .binary (.full op) a b => do binary op (← operand vars env a) (← operand vars env b)
  | _ => none

def analyze (vars : Vars) (env : Env) (e : Expr) :=
  match e with
  | .cast .u64 (.load (.outer p)) => (number? vars p).bind env.lookup
  | _ => (Mapping.Facts.read? e).bind (fun x => infer vars env x.val)

structure Context where
  slots : Env
  edit : Option Atom
  deriving DecidableEq, Repr

def Context.set (h : Context) (i : Nat) (v : Atom) := {h with slots := (i,v)::h.slots}
def Context.start (i k : Nat) : Context := ⟨[(k,col),(i,row)],none⟩

def protectedKeys (p : Plan) (vars : Vars) := [word? vars p.rows,word? vars p.cols,
    p.input.bind (fun a => view? vars a.view),p.output.bind (fun a => view? vars a.view true)]

def target (p : Plan) (vars : Vars) (v : Place) : Option Nat := (word? vars v).filter (fun i => some i ∉ protectedKeys p vars)

def small : Atom → Bool
  | .sample => true
  | .masked _ k => k.toNat < 2^32
  | _ => false

def writable (p : Plan) (vars : Vars) (v : Place) (a : Atom) :=
  (number? vars v).filter fun i => decide (some i ∉ protectedKeys p vars ∧ (word32 vars i → small a))

def controlled (p : Plan) := ∀ a ∈ p.output.toList, a.dx=1 ∧ p.cap.any (fun k => k ≤ a.dy)
instance : Decidable (controlled p) := by unfold controlled; infer_instance

end Vive.C.Views.Rectangle
