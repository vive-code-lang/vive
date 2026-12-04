-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Header
import ViveProofs.Libraries.BTree.Delegate
import ViveProofs.Libraries.BTree.Records

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

abbrev wrap (u : Value) := Value.record [u]
abbrev loan (v : Arena) := ref (wrap v.object)

namespace Lift

inductive Inputs where
  | all
  | one (key : Value) (strict : UInt64)
  | both (lo : Value) (strictLo : UInt64) (hi : Value) (strictHi : UInt64)

def Inputs.arity : Inputs → Nat
  | .all => 0
  | .one .. => 2
  | .both .. => 4

def Inputs.args (x : Inputs) (obj : Value) (out : Option Value) : Slots :=
  match x with
  | .all => #[ref obj,out]
  | .one k s => #[ref obj,ref k,word s,out]
  | .both k s h t => #[ref obj,ref k,word s,ref h,word t,out]

def Inputs.bank (x : Inputs) (obj : Value) : Bank :=
  let b := Bank.empty.set 0 (ref (wrap obj))
  match x with
  | .all => b
  | .one k s => (b.set 1 (ref k)).put 2 s
  | .both k s h t => (((b.set 1 (ref k)).put 2 s).set 3 (ref h)).put 4 t

def code (arity : Nat) (worker : String) : List Instr :=
  let pos := arity+1
  let parent := if arity = 2 then 4 else pos+2
  let item := if arity = 2 then 5 else pos+1
  [.step (.borrow parent 0 ⟨true,[0]⟩) 1 1,
   .step (.call worker [] (parent :: List.range' 1 arity ++ [item]) []) 2 6,
   .step (.pack pos [item]) 3 3,
   .jump 8,
   .ret true,
   .ret false,
   .step (.endLoans [parent]) 7 7,
   .jump 5,
   .step (.endLoans [parent]) 9 9,
   .jump 4]

theorem lift {x : Inputs} {u : Option Value} (get : Target p) (w : Body q (code x.arity get.name) 2)
    (run_ : Returns p pol fuel (Machine.frame get.proc (x.args obj none)) m u.isSome (x.args obj u) mem) :
    ∃ n, Returns p pol n (Machine.frame q (x.args (wrap obj) none)) m u.isSome (x.args (wrap obj) (u.map wrap)) mem := by
  let parent := if x.arity = 2 then 4 else x.arity+3
  let item := if x.arity = 2 then 5 else x.arity+2
  apply StructuralKeys.Owned.returns
  refine Produces.start w (n:=x.arity+4) (s:=x.bank obj) ?_ (by cases x <;> rfl)
  refine At.borrow (w.site 0) obj (by cases x <;> rfl) ?_
  refine At.call get (w.site 1) (·.set item u) run_ (by cases x <;> rfl) (by cases x <;> exact Nat.le_refl _)
    (restore_set (by cases x <;> simp [item,Inputs.arity]) (by cases x <;> rfl)) ?_
  cases u with
  | none =>
    refine At.clear (w.site 6) parent (by cases x <;> rfl) (At.jump (w.site 7) ?_)
    exact At.finish (w.site 5) (x.args (wrap obj) none) (by cases x <;> rfl) ⟨rfl,rfl,rfl⟩
  | some v =>
    refine Records.pack (w.site 2) [v] (by cases x <;> rfl) (At.jump (w.site 3) ?_)
    refine At.clear (w.site 8) parent (by cases x <;> rfl) (At.jump (w.site 9) ?_)
    exact At.finish (w.site 4) (x.args (wrap obj) (some (wrap v))) (by cases x <;> rfl) ⟨rfl,rfl,rfl⟩

end Lift

end Shared

end ViveProofs.Libraries.BTree
