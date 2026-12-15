-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Indexed
import ViveProofs.Libraries.BinaryHeap.Rise.Worker
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BinaryHeap.Push

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)
open Collection.Dense

def code (push climb : String) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,
   .step (.len 3 2) 2 2,
   .step (.call push [] [2, 1] []) 3 6,
   .step (.call climb [] [2, 3] []) 4 3,
   .step (.pack 0 [2]) 5 5,
   .ret true,
   .step (.pack 0 [2]) 7 7,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (key : Plan) where
  push : Target p
  climb : Target p
  insert : Adapter.Implementation (Insert.ordinary false) p push.proc
  rise : Rise.Layout p climb.proc key
  body : Body q (code push.name climb.name) 2

def inspect (p : Checked) (q : CheckedProc) (key : Plan) : Option (Layout p q key) := do
  let a ← target p q 2
  let b ← target p q 3
  return ⟨a,b,←Insert.offer? true false p a.proc,←Rise.inspect p b.proc key,(←body? q (code a.name b.name) 2).down⟩

structure Input (key : Plan) extends Insert.Request where
  heap : Ordered key items
  member : key.Ready item

def args (cap : Nat) (xs : Storage) (x : Option Value) := #[some (object cap xs),x]
def Input.args (s : Input key) := Push.args s.cap s.items (some s.item)
def Input.room (s : Input key) := Insert.room s.toRequest

def post (s : Input key) : Post := fun ok fields after =>
  ok=s.room.ok ∧ after=s.room.mem ∧
  if ok then ∃ out, fields=args s.room.cap out none ∧ Repaired key (s.items.size+1) (s.items.push s.item) out
  else fields=s.args

theorem offer (g : Layout p q key) (s : Input key) :
    ∃ n, Returns p s.policy n (Machine.frame g.push.proc (Insert.slots s.cap s.items none (some s.item))) s.mem
      s.room.ok (if s.room.ok then Insert.slots s.room.cap (s.items.push s.item) none none
        else Insert.slots s.cap s.items none (some s.item)) s.room.mem := by
  have ran := g.insert.executes s.toRequest
  simp only [Adapter.Call.runs,Insert.ordinary,Bool.false_eq_true,↓reduceIte,Nat.le_refl,Insert.last] at ran
  exact ⟨_,ran⟩

theorem appended (s : Input key) (on : s.room.ok=true) :
    let ys := s.items.push s.item
    Ready key ys ∧ Rising key.order (contents ys) (s.items.size+1) s.items.size := by
  let ys := s.items.push s.item
  have before (i : Nat) (lt : i<s.items.size) : contents ys i=contents s.items i := by
    simp [contents,ys,Array.getElem?_push,show i≠s.items.size by omega,show s.items.size≠i by omega]
  have last_ : contents ys s.items.size=s.item := by simp [contents,ys]
  have fit : s.items.size<s.room.cap ∧ s.room.cap<UInt64.size := Insert.sufficient _ on
  have width : ys.size=s.items.size+1 := Array.size_push ..
  refine ⟨⟨by rw [width];omega,fun i lo => ?_⟩,Rising.append ?_⟩
  · by_cases early : i<s.items.size
    · rw [before _ early];exact s.heap.keys _ early
    have eq : i=s.items.size := by change i<ys.size at lo;omega
    rw [eq,last_];exact s.member
  intro p c _ edge low
  have lt := edge.higher
  rw [before _ low,before _ (by omega)]
  exact s.heap.tree p c (by omega) edge low

end ViveProofs.Libraries.BinaryHeap.Push
