-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteInputs
import Vive.Core.ScalarInputs.Plan
import ViveProofs.Inputs.Projection

/-! Eligibility to pass a descriptor or scalar by value includes
    every physical instruction. Forwarding the formal to more than
    one argument requires permission for each such position. -/
namespace ViveProofs.Inputs
open Vive.Core
open FormalPlan (Edge Rules Summaries)

inductive Kind where | descriptor | word
  deriving DecidableEq

/-- The worker can receive a plain scalar by value when it never takes that
    slot's address. Language-level read permission has no such condition. -/
def AddressFree (code : List Instr) (i : Nat) :=
  ∀ ins ∈ code, ScalarInputs.addressed? ins ≠ some i

def Kind.eligible (k : Kind) (q : CheckedProc) (i : Nat) (s : Slot) : Prop := match k with
  | .word =>
    let loan := q.decl.nativeLeaf.isNone ∧ ∃ a ∈ q.decl.args, a.sharedReferenceInput ∧ a.ty.referent.isScalar
    ((s.ty = .word ∨ loan ∧ s.ty.isScalar) ∧ AddressFree q.code.toList i) ∧ ScalarInputs.eligible q i
  | .descriptor => s.live ∧ s.origins = none ∧ (s.ty.isByteView ∨ ∃ t, s.ty = .slice t) ∧
      q.decl.nativeLeaf ≠ some (.region .edit) ∧
      ∀ w, q.decl.nativeLeaf = some (.linked w) → i ∈ w.retained

def Kind.initial (k : Kind) (q : CheckedProc) (i : Nat) :=
  ∃ s, q.decl.args[i]? = some s ∧ k.eligible q i s

def Kind.permits (k : Kind) (d : Proc) (p : Available) (i : Nat) : Instr → Prop
  | .step (.call name _ args windows) _ _ => ∀ j, args[j]? = some i →
      p (name,j) ∧ (k = .word → windows.any (·.position == j) = false)
  | .step op _ _ => match k with
    | .descriptor => Range.preservesSlot i op
    | .word => ScalarInputs.formalKeeps d i op
  | _ => True

def Kind.accepts (k : Kind) (q : CheckedProc) (p : Available) (i : Nat) :=
  k.initial q i ∧ ∀ ins ∈ q.code.toList, k.permits q.decl p i ins

def Kind.provides (k : Kind) (g : Checked) (p : Available) (j : Edge) :=
  ∃ q ∈ g.procs, q.decl.name = j.1 ∧ k.accepts q p j.2

def Kind.closed (k : Kind) (g : Checked) (p : Available) := ∀ j, p j → k.provides g p j

def Kind.allow (k : Kind) (g : Checked) (j : Edge) := ∃ p, k.closed g p ∧ p j

def Kind.rules (k : Kind) := match k with
  | .descriptor => ByteInputs.rules
  | .word => ScalarInputs.wordRules

def Kind.table (k : Kind) (g : Checked) : Summaries :=
  g.procs.map fun q => (q.decl.name,k.rules q)

def Offers (rs : Rules) (p : Available) (i : Nat) :=
  ∃ vs, (i,vs) ∈ rs ∧ Contains p vs

def Distinct (g : Checked) := (g.procs.map (·.decl.name)).Nodup

theorem Distinct.names {k : Kind} (h : Distinct g) : Unique (k.table g) := by
  simp only [Unique,Kind.table,List.map_map]
  exact h

theorem contains_append : Contains p (xs ++ ys) ↔ Contains p xs ∧ Contains p ys := by
  exact ⟨fun m => ⟨fun k a => m k (List.mem_append_left _ a),fun k a => m k (List.mem_append_right _ a)⟩,
    fun h k a => (List.mem_append.mp a).elim (h.1 k) (h.2 k)⟩

theorem contains_cons : Contains p (k :: xs) ↔ p k ∧ Contains p xs := List.forall_mem_cons

end ViveProofs.Inputs
