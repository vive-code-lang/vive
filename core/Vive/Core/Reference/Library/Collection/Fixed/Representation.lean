-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Fixed.Push.Model

/-! An array of equally wide logical rows is represented by its
    flattened residents and explicit count. Projection recovers
    each original row, including zero-width rows. -/
namespace Vive.Core.Reference.Library.Collection

namespace Fixed

abbrev Rows := List (List Value)
def rectangular (w : Nat) (xs : Rows) := ∀ row∈xs,row.length=w
structure Represents (t : Table) (xs : Rows) : Prop where
  valid : t.Valid
  count : t.count.toNat=xs.length
  shape : rectangular t.width.toNat xs
  contents : t.cells.items.toList=xs.flatten
def unview : Value → List Value
  | .slice a lo hi => (a.toList.drop lo).take (hi-lo)
  | _ => []
private theorem extract (xs : Rows) (shape : rectangular k xs) (hit : xs[i]?=some values) :
    (xs.flatten.drop (i*k)).take k=values := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    have wid := shape x (by simp)
    cases i with
    | zero =>
      have eq : x=values := Option.some.inj hit
      rw [←eq,←wid]
      simp
    | succ i =>
      have step : (i+1)*k=x.length+i*k := by rw [Nat.add_mul,wid,Nat.one_mul,Nat.add_comm]
      rw [step,List.flatten_cons,List.drop_append]
      exact ih (fun row h => shape row (by simp [h])) hit
theorem Represents.row {t : Table} (rep : Represents t xs) (i : UInt64) :
    (t.part i).map unview=xs[i.toNat]? := by
  rw [Table.part,rep.count]
  split
  · rename_i h
    have found := getElem?_pos xs i.toNat h
    rw [found]
    suffices eq : unview (t.position i.toNat)=xs[i.toNat] by simp [eq]
    simpa [unview,Table.position,Table.first,Nat.add_mul,Nat.add_sub_cancel_left,rep.contents] using extract xs rep.shape found
  · rename_i no
    rw [getElem?_neg xs i.toNat no]; rfl
def newTable (w : UInt64) (n : Nat) : Table := ⟨⟨n,#[]⟩,w,0⟩
theorem empty (n : Nat) (fit : n ≤ Dense.limit) (w : UInt64) : Represents (newTable w n) [] :=
  ⟨⟨⟨Nat.zero_le _,fit⟩,Nat.zero_mul _⟩,rfl,by simp [rectangular],rfl⟩
theorem Push.Request.updates (r : Push.Request) (rep : Represents r.table xs) :
    Represents r.table_ (if r.ok then xs++[r.row.items.toList] else xs) := by
  by_cases yes : r.ok
  · rw [if_pos yes]
    obtain ⟨size,width,cells⟩ := r.added yes
    refine ⟨r.maintains,by simp [size,rep.count],?_,?_⟩
    · rw [width]
      intro v h
      rcases List.mem_append.mp h with h | h
      · exact rep.shape v h
      · have dst : v=r.row.items.toList := by simpa using h
        rw [dst]; exact r.fits
    · simp [cells,rep.contents]
  · simpa [yes,Push.Request.table_] using rep

end Fixed

end Vive.Core.Reference.Library.Collection
