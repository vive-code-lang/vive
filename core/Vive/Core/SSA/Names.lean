-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic

/-! The value names and incoming edges of a block parameter. Join
    construction and simplification work directly on this representation. -/
namespace Vive.Core.SSA

/-- A static definition. A loop parameter and an instruction result acquire
    a new dynamic instance on each visit to their block. -/
inductive Value where
  | input (slot : Nat)
  | result (pc slot : Nat) (ok : Bool)
  | param (pc slot : Nat)
  | literal (n : UInt64)
  | boolean (b : Bool)
  | vacant
  deriving BEq, DecidableEq, Hashable, Ord, Inhabited, Repr

instance : LawfulBEq Value where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all! [BEq.beq, instBEqValue]
  rfl := by intro a; cases a <;> simp! [BEq.beq, instBEqValue]

def Value.home? : Value → Option Nat
  | .input i | .result _ i _ | .param _ i => some i
  | .literal _ | .boolean _ | .vacant => none

inductive Exit where
  | success | refusal | preflight
  deriving BEq, Hashable, Ord, Repr, Inhabited

inductive Edge where
  | entry
  | from (pc : Nat) (exit : Exit)
  deriving BEq, Hashable, Ord, Repr, Inhabited

/-- Every parameter of a join shares the ordered predecessor list. Store
    one common value and only the edges that carry a different definition. -/
structure Parameter where
  value : Value
  edges : List Edge
  arity : Nat
  common : Value
  overrides : Std.HashMap Edge Value
  /-- First incoming occurrence of each distinct value, in edge order. -/
  inputs : List Value
  deriving Inhabited

def Parameter.onEdge (p : Parameter) (edge : Edge) :=
  if p.arity ≤ 2 then (p.inputs[p.edges.idxOf edge]?).getD .vacant else p.overrides.getD edge p.common

def Parameter.incoming (p : Parameter) :=
  if p.arity ≤ 2 then p.edges.zip p.inputs else p.edges.map fun e => (e,p.onEdge e)

instance : Repr Parameter where reprPrec p n := reprPrec (p.value,p.incoming) n

end Vive.Core.SSA
