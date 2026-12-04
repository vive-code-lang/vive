-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Edge.Worker
import ViveProofs.Libraries.BTree.Projection.Set

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Edge

open Resident (dropRef)

def flag (last : Bool) : UInt64 := if last then 1 else 0
def rank (v : Arena) (last : Bool) := endpoint (flag last) 0 v.n
abbrev item (v : Arena) (last : Bool) := binding v.toStore (rank v last)
abbrev key (v : Arena) (last : Bool) := member v.toStore (rank v last)

namespace Map

def code (read : String) (last : Bool) : List Instr :=
  [.step (.set 2 (.lit (flag last))) 1 1,
   .step (.call read [] [0,2,1] []) 2 3,
   .ret true,.ret false]

structure Layout (p : Checked) (q : CheckedProc) (last : Bool) where
  target_ : Target p
  body : Body q (code target_.name last) 1
  child : Edge.Layout p target_.proc

def inspect (p : Checked) (q : CheckedProc) (last : Bool) : Option (Layout p q last) := do
  let t ← target p q 1
  return ⟨t,(← body? q (code t.name last) 1).down,← Edge.inspect p t.proc⟩

def args (v : Arena) (out : Option Value) := #[ref v.object,out]

theorem worker (g : Layout p q last) (v : Arena) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v none)) m (rank v last).isSome (args v (item v last)) m := by
  obtain ⟨_,ran⟩ := Edge.worker (pol:=pol) (m:=m) g.child v (flag last) valid
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (ref v.object)) ?_ rfl
  refine At.write (g.body.site 0) 2 (flag last) rfl ?_
  refine At.call g.target_ (g.body.site 1) (·.set 1 (item v last)) ran rfl (by exact Nat.le_refl 3)
    (restore_set (by simp) rfl) ?_
  unfold rank
  cases (endpoint (flag last) 0 v.n).isSome with
  | true => exact At.finish (g.body.site 2) (args v (item v last)) rfl ⟨rfl,rfl,rfl⟩
  | false => exact At.finish (g.body.site 3) (args v (item v last)) rfl ⟨rfl,rfl,rfl⟩

end Map

namespace SelectKey

def code (first last : String) : List Instr :=
  [.step (.cmp .eq (.reg 1) (.lit 0)) 1 3,
   .step (.call first [] [0, 3] []) 2 7,
   .jump 4,
   .step (.call last [] [0, 3] []) 4 7,
   .step (.borrow 2 3 ⟨true,[0]⟩) 5 5,
   .jump 8,
   .ret true,
   .ret false,
   .step (.endLoans [3]) 9 9,
   .jump 6]

structure Layout (p : Checked) (q : CheckedProc) where
  first : Target p
  last : Target p
  body : Body q (code first.name last.name) 1
  one : Map.Layout p first.proc false
  two : Map.Layout p last.proc true

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 1
  let b ← target p q 3
  return ⟨a,b,(← body? q (code a.name b.name) 1).down,← Map.inspect p a.proc false,← Map.inspect p b.proc true⟩

abbrev args (v : Arena) (last : Bool) := Edge.args v (flag last)
def start (v : Arena) (last : Bool) := (Bank.empty.set 0 (ref v.object)).put 1 (flag last)

def post (v : Arena) (last : Bool) (rank : Option Nat) (m : Memory) : Post := fun ok slots after =>
  ok = rank.isSome ∧ slots = args v last (member v.toStore rank) ∧ after=m

private theorem afterPair (g : Layout p q) (v : Arena) (last : Bool) (k : Option Nat) :
    At p pol q 4 (if k.isSome then (if last then 4 else 2) else 7) m ((start v last).set 3 (binding v.toStore k))
      (post v last k m) := by
  cases k with
  | none => exact At.finish (g.body.site 7) (args v last none) rfl ⟨rfl,rfl,rfl⟩
  | some i =>
    have result : At p pol q 4 4 m ((start v last).set 3 (ref (v.pair i))) (post v last (some i) m) := by
      refine At.borrow (g.body.site 4) (v.key i) rfl (At.jump (g.body.site 5) ?_)
      refine At.advance (g.body.site 8) (ok:=true) (t:=(start v last).set 2 (ref (v.key i))) (after:=m) rfl (At.jump (g.body.site 9) ?_)
      exact At.finish (g.body.site 6) (args v last (ref (v.key i))) rfl ⟨rfl,rfl,rfl⟩
    cases last with
    | true => exact result
    | false => exact At.jump (g.body.site 2) result

theorem worker (g : Layout p q) (v : Arena) (last : Bool) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v last none)) m (rank v last).isSome
      (args v last (key v last)) m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=4) (s:=start v last) ?_ rfl
  cases last with
  | false =>
    obtain ⟨_,ran⟩ := Map.worker (pol:=pol) (m:=m) g.one v valid
    refine At.zero (g.body.site 0) 0 rfl (fun _ => ?_) (by simp)
    refine At.call g.first (g.body.site 1) (·.set 3 (item v false)) ran rfl (by exact Nat.le_refl 2)
      (restore_set (by simp) rfl) ?_
    exact afterPair g v false (rank v false)
  | true =>
    obtain ⟨_,ran⟩ := Map.worker (pol:=pol) (m:=m) g.two v valid
    refine At.zero (g.body.site 0) 1 rfl (by simp) (fun _ => ?_)
    refine At.call g.last (g.body.site 3) (·.set 3 (item v true)) ran rfl (by exact Nat.le_refl 2)
      (restore_set (by simp) rfl) ?_
    exact afterPair g v true (rank v true)

end SelectKey

end Edge

end ViveProofs.Libraries.BTree
