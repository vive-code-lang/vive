-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.WordSet.Cells
import Vive.Core.Reference.Library.SetProbe.Take

/-! Removing a matching owner preserves the position of every other
    resident and makes the removed slot the first reusable hole. -/
namespace Vive.Core.Reference.Library.OwnerSet.Request
open WordSet (Directory pred Cut Cells Added vacant encode)
variable (r : Request)

def root (r : Request) := some (keys.home r.table.cap r.key)
def pos (r : Request) := pred (.head r.root) r.probe.cut.before
def unlink (r : Request) (i : Nat) : Table :=
  ⟨r.table.forest.recycle r.root r.probe.cut.before i r.probe.cut.rest.tail,Cells.erase r.table.slots i⟩
def erase (r : Request) := match r.index with | none => r.table | some i => r.unlink i

theorem divided (hit : r.index=some i) :
    r.table.forest.path r.root=r.probe.cut.before++i::r.probe.cut.rest.tail := by
  have pieces : r.table.forest.path r.root=r.probe.cut.before++r.probe.cut.rest := Cut.halves ..
  change r.probe.cut.rest.head?=some i at hit
  rw [pieces];cases e : r.probe.cut.rest <;> simp_all

theorem stored (hit : r.index=some i) : r.table.at? i=some (r.get i) := by
  have member : i∈r.table.nodes r.key := by
    change i∈r.table.forest.path r.root
    rw [r.divided hit];exact List.mem_append_right _ (.head _)
  obtain ⟨y,e⟩ := r.valid.resident member
  simp [get,e]
theorem inside (hit : r.index=some i) : i<r.table.top :=
  (List.getElem?_eq_some_iff.mp (Option.join_eq_some.mp (r.stored hit))).choose
theorem backed (hit : r.index=some i) : r.pos.backed r.table.cap := by
  rcases WordSet.pred_address (.head r.root) r.probe.cut.before with e | ⟨j,pre,e⟩
  · rw [pos,e]
    have lt := Nat.lt_of_lt_of_le (r.inside hit) r.valid.extent
    exact Digest.bucket_lt _ (WordSet.dir_fit r.valid.fits) (by unfold WordSet.dirs;omega)
  · rw [pos,e]
    have member : j∈r.probe.nodes := by
      change j∈r.table.forest.path r.root
      rw [r.divided hit];exact List.mem_append_left _ pre
    exact (r.probe.slot _ member).1

@[simp] theorem width (i) : (r.unlink i).cap=r.table.cap := rfl
@[simp] theorem top (i) : (r.unlink i).top=r.table.top := Cells.erase_size ..
theorem resident (hit : r.index=some i) : r.hit=some (r.get i) := by rw [←r.matching,hit];rfl
theorem removed (hit : r.index=some i) : Added (r.unlink i).items r.table.items (r.get i) :=
  Cells.removed (Option.join_eq_some.mp (r.stored hit))
theorem slot (hit : r.index=some i) (j : Nat) :
    (r.unlink i).at? j=if j=i then none else r.table.at? j := by
  change (Cells.erase r.table.slots i)[j]?.join=_
  rw [Cells.at_erase (r.inside hit)]
  split <;> rfl

theorem erased : r.erase.Valid := by
  unfold erase
  cases h : r.index with
  | none => exact r.valid
  | some i =>
    refine ⟨r.valid.fits,by rw [top,width];exact r.valid.extent,?_,?_⟩
    · intro j l x y a b same
      rw [r.slot h j] at a
      rw [r.slot h l] at b
      split at a
      · contradiction
      split at b
      · contradiction
      exact r.valid.unique j l x y a b same
    · have mark : (r.unlink i).place=WordSet.place r.table.place i (some none) := by
        funext j
        unfold Table.place
        rw [width,show (r.unlink i).slots=Cells.erase r.table.slots i from rfl,Cells.at_erase (r.inside h)]
        unfold WordSet.place;split <;> rfl
      rw [mark];exact r.valid.paths.recycle (r.divided h)

/-- After removal the queried contents are absent, even for a query
    with a different allocation identity from the removed owner. -/
theorem missing : r.erase.lookup r.key=none := by
  unfold erase
  cases h : r.index with
  | none =>
    change r.hit=none
    rw [←r.matching,h];rfl
  | some i =>
    have yes : (r.get i).same r.key := by
      have got : r.table.items.find? (·.same r.key)=some (r.get i) := r.resident h
      exact List.find?_some (p:=fun x : OwnerKey.Key => x.same r.key) got
    apply List.find?_eq_none.mpr
    intro y mem other
    obtain ⟨j,slot⟩ := ((r.unlink i).member y).1 mem
    rw [r.slot h j] at slot
    split at slot
    · contradiction
    · rename_i ne
      exact ne (r.valid.unique j i y _ slot (r.stored h) (OwnerKey.Key.same_of_match other yes))

def physical (i : Nat) (hit : r.index=some i) : SetProbe.Take.Input Value where
  row := r.table.row
  dir := r.table.dir
  top := r.table.top
  pos := r.pos
  idx := i
  value := (r.get i).owner
  fits := r.valid.fits
  pred := r.backed hit
  inside := Nat.lt_of_lt_of_le (r.inside hit) r.valid.extent
  width := rfl
  item := by change (r.table.at? i).map _=_;rw [r.stored hit];rfl
  policy := r.policy
  mem := r.mem

private theorem row (hit : r.index=some i) : (r.unlink i).row=r.table.row.take i := by
  have len := (r.removed hit).size
  simp only [Table.row,width,len,WordDeque.Image.take,WordDeque.Image.write,Nat.add_sub_cancel]
  congr 1;funext j;rw [r.slot hit j]
  by_cases e : j=i
  · simp [e]
  · simp [e,Ne.symm e]

theorem restored (hit : r.index=some i) : (r.physical i hit).after=r.erase.owner := by
  let x := r.physical i hit
  have dir : (r.unlink i).dir=x.threaded.set vacant (encode i) :=
    WordSet.Forest.recycled (r.backed hit)
  rw [erase,hit,Table.owner,top,width,row r hit,dir,Directory.free]
  simp only [Directory.set,WordSet.same]
  rfl
end Vive.Core.Reference.Library.OwnerSet.Request
