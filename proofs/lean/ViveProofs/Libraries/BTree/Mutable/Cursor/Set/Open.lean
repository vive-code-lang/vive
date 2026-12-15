-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Cursor.Set.Visit
import ViveProofs.Libraries.BTree.Mutable.Cursor.Seek
import ViveProofs.Libraries.BTree.Range.Bounds

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor.Set.Open

open Traversal

private def count (bounded : Bool) := if bounded then 5 else 3
private def indices (bounded : Bool) := if bounded then [5,1,2,6] else [3,4]

def code (bounded : Bool) (front back : String) : List Instr :=
  let n := count bounded
  [.step (.unpack 0 [n]) 1 1,
   .step (.cmp .eq (.reg (n-2)) (.lit 0)) 2 5,
   .step (.call front [] (indices bounded) []) 3 8,
   .step (.pack (n-1) [n+1]) 4 4,.ret true,
   .step (.call back [] (indices bounded) []) 6 8,
   .step (.pack (n-1) [n+1]) 7 7,.ret true,
   .step (.pack 0 [n]) 9 9,.ret false]

abbrev Inner (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) (back : Bool) : Bool → Type
  | false => Start.Layout p q (Range.dir back)
  | true => Seek.Layout p q k (Range.dir back)

def readInner (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) (back : Bool) :
    (bound : Bool) → Option (Inner p q k back bound)
  | false => Start.inspect p q (Range.dir back)
  | true => Seek.inspect p q k (Range.dir back)

structure Layout (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) (bounded : Bool) where
  front : Target p
  back : Target p
  body : Body q (code bounded front.name back.name) 2
  left : Inner p front.proc k false bounded
  right : Inner p back.proc k true bounded

def inspect (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) (bounded : Bool) :
    Option (Layout p q k bounded) := do
  let a ← target p q 2
  let b ← target p q 5
  return ⟨a,b,(← body? q (code bounded a.name b.name) 2).down,
    ← readInner p a.proc k false bounded,← readInner p b.proc k true bounded⟩

private def input (lim : Range.Bound v) (b : Bool) : Option Tape → Slots :=
  match lim with
  | none => Start.args v (Range.dir b)
  | some h => Seek.args (h.query b)

private theorem call_ (lim : Range.Bound v) (b : Bool) (g : Inner p q v.projection b lim.isSome)
    (tree : Shape v z) (cut : lim.cut b k) :
    Produces p pol (Machine.frame q (input lim b none)) m
      (openPost (input lim b) v (Range.dir b) k pol z m) := by
  cases lim with
  | none =>
    have e : k = first (Range.dir b) 0 v.n := by cases b <;> exact cut
    rw [e]
    exact Start.worker g tree
  | some h => exact Seek.worker (h.query b) g cut tree

def args (lim : Range.Bound v) (r : UInt64) (b : Bool) (out : Option Tape) : Slots :=
  let set_ := if out.isSome then none else some (wrap v.object)
  let cur := out.map fun t => wrap (image v (Range.dir b) t)
  match lim with
  | none => #[set_,word r,cur]
  | some h => #[set_,some h.needle,word h.strict,word r,cur]

def post (lim : Range.Bound v) (r : UInt64) (b : Bool) (pol : RunPolicy) (z : Nat) (m : Memory) : Post :=
  fun ok vals mem => ∃ k, lim.cut b k ∧ openPost (args lim r b) v (Range.dir b) k pol z m ok vals mem

private def init (lim : Range.Bound v) (r : UInt64) :=
  let s := Bank.empty.set 0 (some (wrap v.object))
  match lim with
  | none => s.put 1 r
  | some h => ((s.set 1 (some h.needle)).put 2 h.strict).put 3 r

private theorem choose (lim : Range.Bound v) (r : UInt64) (b : Bool)
    (g : Layout p q v.projection lim.isSome) (tree : Shape v z) :
    At p pol q (count lim.isSome+2) (if b then 5 else 2) m
      (Records.scatter (init lim r) 0 [count lim.isSome] [v.object]) (post lim r b pol z m) := by
  let target_ := if b then g.back else g.front
  let n := count lim.isSome
  let pc := if b then 5 else 2
  have child : Inner p target_.proc v.projection b lim.isSome := by
    cases b
    · exact g.left
    · exact g.right
  have here : q.code[pc]? = some (.step (.call target_.name [] (indices lim.isSome) []) (pc+1) 8) := by
    cases b <;> exact g.body.site _
  have pack_ : q.code[pc+1]? = some (.step (.pack (n-1) [n+1]) (pc+2) (pc+2)) := by
    cases b <;> exact g.body.site _
  have yes : q.code[pc+2]? = some (.ret true) := by cases b <;> exact g.body.site _
  obtain ⟨k,cut⟩ := lim.exists_cut b
  obtain ⟨_,_,_,_,ran,out,rfl,rfl,ready⟩ := call_ (pol:=pol) (m:=m) lim b child tree cut
  cases out with
  | none =>
    refine At.call target_ here id ran (by cases lim <;> rfl) (restore_keep (by cases lim <;> rfl)) ?_
    refine Records.pack (g.body.site 8) [v.object] (by cases lim <;> rfl) ?_
    exact At.finish (g.body.site 9) (args lim r b none) (by cases lim <;> rfl) ⟨k,cut,none,rfl,rfl,ready⟩
  | some t =>
    let item := image v (Range.dir b) t
    refine At.call target_ here (fun u => (u.set n none).set (n+1) (some item)) ran (by cases lim <;> rfl)
      (restore_pair (by cases lim <;> rfl)
        (by cases lim <;> simp [indices,n,count]) (by cases lim <;> simp [indices,n,count])) ?_
    refine Records.pack pack_ [item] (by cases lim <;> rfl) ?_
    exact At.finish yes (args lim r b t) (by cases lim <;> rfl) ⟨k,cut,some t,rfl,rfl,ready⟩

theorem worker (lim : Range.Bound v) (r : UInt64) (g : Layout p q v.projection lim.isSome) (tree : Shape v z) :
    Produces p pol (Machine.frame q (args lim r (r != 0) none)) m (post lim r (r != 0) pol z m) := by
  refine Produces.start g.body (n:=count lim.isSome+2) (s:=init lim r) ?_ (by cases lim <;> rfl)
  refine Records.unpack (g.body.site 0) [v.object] (by cases lim <;> rfl) ?_
  refine At.zero (g.body.site 1) r (by cases lim <;> rfl) ?_ ?_
  · intro h
    rw [show (r != 0) = false by simp [h]]
    exact choose lim r false g tree
  · intro h
    rw [show (r != 0) = true by simp [h]]
    exact choose lim r true g tree

end Mutable.Cursor.Set.Open

end ViveProofs.Libraries.BTree
