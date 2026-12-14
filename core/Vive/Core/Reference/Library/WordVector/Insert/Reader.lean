-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.FrameOccupancy.Allocation
import Vive.Core.Reference.Library.Collection.Dense.Insert.Indexed

/-! Insertion into a word vector has the same preflight, allocator
    and ordered exchange loop as insertion of an arbitrary owner. -/
namespace Vive.Core.Reference.Library.WordVector.Insert
open Collection.Dense.Insert

inductive Operation where | push | insert deriving DecidableEq
namespace Operation
def all : List Operation := [.push,.insert]
def name : Operation → String | .push => "push" | .insert => "insert"
def indexed : Operation → Bool | .push => false | .insert => true
def index (q : Operation) (r : Collection.Dense.Insert.Request) := if q.indexed then r.index.toNat else r.items.size
def spec (q : Operation) := replied q.indexed

theorem refused (q : Operation) (r : Collection.Dense.Insert.Request) (no : (ordinary q.indexed r).ok = false) :
    (ordinary q.indexed r).out = (ordinary q.indexed r).args ∧ (ordinary q.indexed r).final.held = r.mem.held := by
  by_cases valid : (if q.indexed then r.index.toNat else r.items.size) ≤ r.items.size
  · simp only [ordinary,if_pos valid] at no ⊢
    simp only [no,Bool.false_eq_true,↓reduceIte,true_and]
    unfold room at no ⊢
    split
    · rfl
    · rename_i full
      split
      · rename_i fit
        simp only [if_neg full,if_pos fit] at no
        have hit : (ticket r).1=false := no
        change (ticket r).2.held = r.mem.held
        let t := ticket r
        have charged := Ownership.requested (policy:=r.policy) (m:=r.mem)
          (n:=Capacity.growth r.cap-r.cap) (show _ = (t.1,t.2) from rfl)
        simpa [t,hit] using charged.2.1
      · rfl
  · simp [ordinary,valid]

theorem added (q : Operation) (r : Collection.Dense.Insert.Request) (yes : (ordinary q.indexed r).ok) :
    ∃ cap xs, (ordinary q.indexed r).out[0]? = some (some (.buffer cap xs)) ∧
      xs.size ≤ cap ∧ cap < 2^64 ∧ q.index r ≤ r.items.size ∧ xs.size = r.items.size+1 ∧
      xs.toList = r.items.toList.take (q.index r) ++ r.item :: r.items.toList.drop (q.index r) := by
  have place : (if q.indexed then r.index.toNat else r.items.size) ≤ r.items.size := by
    by_cases h : (if q.indexed then r.index.toNat else r.items.size) ≤ r.items.size
    · exact h
    · simp [ordinary,h] at yes
  have ok : (room r).ok := by simpa [ordinary,place] using yes
  obtain ⟨spare,bound⟩ := sufficient r ok
  let xs := insertAt r.items (q.index r) r.item
  have size : xs.size=r.items.size+1 := by simp [xs,insertAt];omega
  refine ⟨(room r).cap,xs,?_,size ▸ spare,bound,place,size,rfl⟩
  simp only [ordinary,if_pos place,if_pos ok]
  cases q <;> rfl

end Operation

theorem pushed (r : Collection.Dense.Insert.Request) :
    insertAt r.items (Operation.push.index r) r.item = r.items.push r.item := last ..

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  shape : Shape proc false (if q.indexed then 2 else 1)
  worker : Adapter.Implementation q.spec p proc

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  if h : Shape proc false (if q.indexed then 2 else 1) then
    (Collection.Dense.Insert.tagged? q.indexed p proc).map (Certificate.mk h)
  else none

end Vive.Core.Reference.Library.WordVector.Insert
