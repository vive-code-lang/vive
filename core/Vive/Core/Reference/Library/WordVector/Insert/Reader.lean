-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Allocation
import Vive.Core.Reference.Library.Collection.Dense.Insert.Indexed

/-! A copied offer retains its input. A consuming offer returns a
    rejected resident to the caller. Both may reserve room or use existing capacity. -/
namespace Vive.Core.Reference.Library.WordVector.Insert
open Collection.Dense.Insert
open Collection.Dense.Edit (ReplyKind)

inductive Operation where | push | insert | pushReserved | insertReserved deriving DecidableEq

namespace Operation
def all : List Operation := [.push,.insert,.pushReserved,.insertReserved]
def indexed : Operation → Bool | .insert | .insertReserved => true | _ => false
def grow : Operation → Bool | .push | .insert => true | _ => false
def name (q : Operation) := (if q.indexed then "insert" else "push") ++ (if q.grow then "" else "_reserved")
def index (q : Operation) (r : Request) := if q.indexed then r.index.toNat else r.items.size
def spec (q : Operation) (form : ReplyKind) := replied (w:=form.scalar) q.grow q.indexed form.format

def signature (q : Operation) (proc : CheckedProc) : List ReplyKind := Id.run do
  let some (t,(item,true)::out) := Collection.Dense.Edit.receiver? proc (if q.indexed then 1 else 0) | return []
  return if item == t then Collection.Dense.Edit.replies (t == .word) out else []

theorem refused (q : Operation) (r : Request) (no : (offer q.grow q.indexed r).ok = false) :
    (offer q.grow q.indexed r).out = (offer q.grow q.indexed r).args ∧ (offer q.grow q.indexed r).final.held = r.mem.held := by
  by_cases growing : q.grow
  case neg =>
    by_cases avail : (if q.indexed then r.index.toNat else r.items.size) ≤ r.items.size ∧ r.items.size < r.cap
    · simp only [offer,if_neg growing,Collection.Dense.Insert.spec,if_pos avail] at no
      contradiction
    · simp only [offer,if_neg growing,Collection.Dense.Insert.spec,if_neg avail,and_self]
  simp only [offer,if_pos growing] at no ⊢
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

theorem added (q : Operation) (r : Request) (yes : (offer q.grow q.indexed r).ok) :
    ∃ cap xs, (offer q.grow q.indexed r).out[0]? = some (some (.buffer cap xs)) ∧
      xs.size ≤ cap ∧ cap < 2^64 ∧ q.index r ≤ r.items.size ∧ xs.size = r.items.size+1 ∧
      xs.toList = r.items.toList.take (q.index r) ++ r.item :: r.items.toList.drop (q.index r) := by
  have same : offer q.grow q.indexed r = ordinary q.indexed r := by
    unfold offer
    split
    · rfl
    · rename_i h
      simp only [offer,if_neg h,Collection.Dense.Insert.spec] at yes
      by_cases avail : (if q.indexed then r.index.toNat else r.items.size) ≤ r.items.size ∧ r.items.size < r.cap
      · simp only [Collection.Dense.Insert.spec,ordinary,avail.1,avail.2,room,and_self,↓reduceIte]
      · simp only [if_neg avail] at yes
        contradiction
  rw [same] at yes ⊢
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

theorem pushed (r : Request) :
    insertAt r.items (Operation.push.index r) r.item = r.items.push r.item := last ..

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  form : ReplyKind
  shape : form ∈ q.signature proc
  worker : Adapter.Implementation (q.spec form) p proc

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  (q.signature proc).attach.findSome? fun ⟨form,h⟩ =>
    (tagged? q.grow form.scalar q.indexed form.format p proc).map (Certificate.mk form h)

end Vive.Core.Reference.Library.WordVector.Insert
