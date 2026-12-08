-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import ViveProofs.Arithmetic.Conversion.Library

/-! A result formula specifies one output. For every live
    operand the same selected path can be checked for an
    additional projection retaining its input expression.
    Determinism combines these observations in one frame. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers
open Reference Reference.Library
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Conversion (program)
open FrameOccupancy.Composition (Inputs)
def retaining (t : Expression) : Tree → Tree
  | .accept _ => .accept t
  | .reject => .reject
  | .branch b l r => .branch b (retaining t l) (retaining t r)
private theorem projection (tree : Tree) (t : Expression) (ok : (tree.eval v).isSome) :
    (retaining t tree).eval v=some (t.eval v) := by
  induction tree with
  | accept _ => rfl
  | reject => contradiction
  | branch b a z l r =>
    simp only [Tree.eval,retaining] at *
    split <;> simp_all
abbrev operand (i : Nat) := Expression.word (.input i)
abbrev Kept (p : Checked) (q : CheckedProc) (s : Schema n) (i : Nat) :=
  Program p q i (retaining (operand i) s.tree)
def inspect (p : Checked) (q : CheckedProc) (s : Schema n) (i : Nat) : Option (Kept p q s i) :=
  recognizeProgram? p q i (retaining (operand i) s.tree)
theorem same (left : Machine.exec p pol a f [] m=.ok end_) (right : Machine.exec p pol b f [] m=.ok other) :
    end_=other := by
  have h := more left (Nat.le_max_left a b)
  have k := more right (Nat.le_max_right a b)
  exact Except.ok.inj (h.symm.trans k)
variable {p : Checked} {q : CheckedProc} {s : Schema n} {m : Memory}
theorem kept (h : Kept p q s i) (valid : Inputs p.records q.decl args)
    (ok : (s.tree.eval (inputs args)).isSome)
    (done : Machine.exec p pol k (Machine.frame q args) [] m=.ok (.returned true out,m)) :
    out[i]! =some (.word (inputs args i)) := by
  obtain ⟨tag,slots,ran,returned⟩ := program (extra:=0) (policy:=pol) (m:=m) h valid
  obtain ⟨h1,h2⟩ := Machine.Stop.returned.inj (Prod.mk.inj (same ran done)).1
  subst tag; subst slots
  rw [projection _ _ ok] at returned
  exact returned.2 rfl
private theorem get? {xs : Slots} {i : Nat} {v : Value} (h : xs[i]! =some v) : xs.toList[i]?=some (some v) := by
  rw [CallInventory.value_eq_join] at h
  rw [Array.getElem?_toList];exact Option.join_eq_some.mp h
theorem prefWords {xs : Slots} {args : List UInt64} {v : Value}
    (arg : ∀ i, i < args.length → xs[i]! = word (inputs (args.map word ++ [none]).toArray i))
    (out : xs[args.length]! = some v) : Prefix (args.map word ++ [some v]).toArray xs := by
  unfold Prefix
  apply List.ext_getElem?
  intro i
  by_cases before : i < args.length
  · have a := get? (arg i before)
    simp [inputs, List.getElem?_append, before] at a
    simp [List.getElem?_take, List.getElem?_append, before, show i < args.length + 1 by omega, a]
  · have b := get? out
    by_cases same : i = args.length
    · subst i; simp [List.getElem?_take, b]
    · have large : ¬ i < args.length + 1 := by omega
      simp [List.getElem?_take, large, Nat.le_of_not_gt large]

structure Request (α : Type) where
  input : α
  policy : RunPolicy
  mem : Memory
def call (s : Request α) (xs : List UInt64) (v : Value) : Adapter.Call :=
  let left := xs.map word
  ⟨(left++[none]).toArray,s.mem,s.policy,0,true,(left++[some v]).toArray,s.mem⟩
def one (f : UInt64→Value) (s : Request UInt64) := call s [s.input] (f s.input)
def two (f : UInt64→UInt64→Value) (s : Request (UInt64×UInt64)) := call s [s.input.1,s.input.2] (f s.input.1 s.input.2)
end Numbers

end ViveProofs.Libraries.Authored
