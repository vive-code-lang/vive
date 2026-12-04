-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.GetPair.Worker
import ViveProofs.Libraries.BTree.Bound.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

def Arena.set (v : Arena) := Value.record [v.object]
def member (v : Store) (rank : Option Nat) := rank.map fun i => Value.reference (v.key i)

namespace Set

abbrev Flags := Option (UInt64 × UInt64)

def out (bound : Bool) : Nat := if bound then 4 else 2
def actuals (bound : Bool) := if bound then [6,1,2,3,5] else [4,1,3]

def code (bound : Bool) (get : String) : List Instr :=
  let i := out bound
  [.step (.borrow (i+2) 0 ⟨true,[0]⟩) 1 1,
   .step (.call get [] (actuals bound) []) 2 6,
   .step (.borrow i (i+1) ⟨true,[0]⟩) 3 3,
   .jump 8,.ret true,.ret false,
   .step (.endLoans [i+2]) 7 7,.jump 5,
   .step (.endLoans [i+1,i+2]) 9 9,.jump 4]

def Impl (p : Checked) (q : CheckedProc) (proj : StructuralKeys.Plan) : Bool → Type
  | true => Bound.Layout p q proj
  | false => GetPair.Layout p q proj

def read (p : Checked) (q : CheckedProc) (proj : StructuralKeys.Plan) : (b : Bool) → Option (Impl p q proj b)
  | true => Bound.inspect p q proj
  | false => GetPair.inspect p q proj

structure Layout (p : Checked) (q : CheckedProc) (proj : StructuralKeys.Plan) (bound : Bool) where
  pair_ : Target p
  body : Body q (code bound pair_.name) 2
  inner : Impl p pair_.proc proj bound

def inspect (p : Checked) (q : CheckedProc) (proj : StructuralKeys.Plan) (b : Bool) : Option (Layout p q proj b) := do
  let t ← target p q 1
  return ⟨t,(← body? q (code b t.name) 2).down,← read p t.proc proj b⟩

def inputs (root q : Value) (flags : Flags) (result : Option Value) :=
  match flags with
  | none => #[ref root,ref q,result]
  | some z => #[ref root,ref q,word z.1,word z.2,result]

abbrev args (v : Arena) := inputs v.set
def slots (v : Arena) (q : Value) (flags : Flags) (result : Option Value) : Bank :=
  let start := (Bank.empty.set 0 (ref v.set)).set 1 (ref q)
  match flags with
  | none => start.set 2 result
  | some z => ((start.put 2 z.1).put 3 z.2).set 4 result

private theorem project {v : Arena} {flags : Flags} {rank : Option Nat} (g : Layout p q v.projection flags.isSome)
    (run_ : Returns p pol fuel (Machine.frame g.pair_.proc (inputs v.object needle flags none)) m rank.isSome
      (inputs v.object needle flags (binding v.toStore rank)) m) :
    ∃ n, Returns p pol n (Machine.frame q (args v needle flags none)) m rank.isSome
      (args v needle flags (member v.toStore rank)) m := by
  let i := out flags.isSome
  let s := slots v needle flags none
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=i+3) (s:=s) ?_ (by cases flags <;> rfl)
  refine At.borrow (g.body.site 0) v.object (by cases flags <;> rfl) ?_
  refine At.call g.pair_ (g.body.site 1) (·.set (i+1) (binding v.toStore rank)) run_ (by cases flags <;> rfl)
    (by cases flags <;> apply Nat.le_refl) (restore_set (by cases flags <;> simp [actuals,out,i]) (by cases flags <;> rfl)) ?_
  cases rank with
  | none =>
    refine At.advance (g.body.site 6) (ok:=true) (t:=s) (after:=m) (by cases flags <;> rfl) (At.jump (g.body.site 7) ?_)
    exact At.finish (g.body.site 5) (args v needle flags none) (by cases flags <;> rfl) ⟨rfl,rfl,rfl⟩
  | some j =>
    let k := ref (v.key j)
    refine At.borrow (g.body.site 2) (v.key j) (by cases flags <;> rfl) (At.jump (g.body.site 3) ?_)
    refine At.advance (g.body.site 8) (ok:=true) (t:=slots v needle flags k) (after:=m) (by cases flags <;> rfl) (At.jump (g.body.site 9) ?_)
    exact At.finish (g.body.site 4) (args v needle flags k) (by cases flags <;> rfl) ⟨rfl,rfl,rfl⟩

theorem get {v : Arena} (g : Layout p q v.projection false) (x : Lookup v) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v x.needle none none)) m x.rank.isSome
      (args v x.needle none (member v.toStore x.rank)) m := by
  obtain ⟨_,ran⟩ := GetPair.worker (m:=m) (pol:=pol) g.inner x valid
  exact project (flags:=none) g ran

theorem bound {v : Arena} {x : Query v} (g : Layout p q v.projection true) (cut : x.Cut k) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v x.needle (some (x.exclusive,x.reverse)) none)) m (x.answer k).isSome
      (args v x.needle (some (x.exclusive,x.reverse)) (member v.toStore (x.answer k))) m := by
  obtain ⟨_,ran⟩ := Bound.worker (m:=m) (pol:=pol) g.inner cut valid
  exact project (flags:=some (x.exclusive,x.reverse)) g ran

end Set

end ViveProofs.Libraries.BTree
