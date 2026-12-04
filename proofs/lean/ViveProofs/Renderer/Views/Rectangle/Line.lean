-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Commands

/-! The ordinary loop visits a complete row, then advances its
    row counter and resumes at the outer label. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle C.Views.Program
open Paint (slot)
variable {q : Plan} {j : Job} {orig m : Heap} {basis s : Slots}
variable {find : Resolver} {w : Worker} {ks : List Saved}

def line (row start n : Nat) := (List.range' start n).map (Point.mk row)
def endRow (j : Job) (row : Nat) := Point.mk row (j.cols.toNat-1)
variable (c : Check find w q)

def applyEdits (j : Job) (orig : Heap) (xs : List Point) (m : Heap) := xs.foldl (edit c j orig) m

def price (j : Job) := j.cols.toNat * fee c + 5

variable (frame : Board q w.vars j basis s c.out) (h : Holds q j orig m)
variable (gap : C.Views.Rectangle.disjoint j.src j.dst) {a b : Nat}
variable (lt : a < j.rows.toNat) (u : readWord s c.i = some a.toUInt64)
include frame h gap lt u

private theorem columns_ (v : readWord s c.k = some b.toUInt64) (size : b+(k+1)=j.cols.toNat) :
    let out := applyEdits c j orig (line a b (k+1)) m
    ∃ t, Board q w.vars j basis t c.out ∧ Holds q j orig out ∧ Mark c j orig (endRow j a) t ∧
      Seg find ks w ((k+1)*fee c+1) c.route.header s m c.route.update t out := by
  induction k generalizing b s m with
  | zero =>
    obtain ⟨t,tf,hf,at_,pass⟩ := take (ks:=ks) (x:=⟨a,b⟩) c frame h u v gap ⟨lt,by change b<j.cols.toNat;omega⟩
    have next_ := slot_next c at_
    have stop := inner (ks:=ks) (m:=edit c j orig m ⟨a,b⟩) c tf next_ (by change b+1 ≤ j.cols.toNat;omega)
    rw [if_neg (show ¬b+1 < j.cols.toNat by omega)] at stop
    exact ⟨t,tf,hf,by simpa only [endRow,show j.cols.toNat-1=b by omega] using at_,combine pass stop (by simp;omega)⟩
  | succ k ih =>
    obtain ⟨t,tf,hf,at_,pass⟩ := take (ks:=ks) (x:=⟨a,b⟩) c frame h u v gap ⟨lt,by change b<j.cols.toNat;omega⟩
    obtain ⟨r,h',k',out,reply⟩ := ih (b:=b+1) tf hf (slot_row c at_) (slot_next c at_) (by omega)
    exact ⟨r,h',k',out,combine pass reply (by simp only [Nat.succ_mul];omega)⟩

theorem linearRow (pos : 0 < j.cols.toNat) :
    let out := applyEdits c j orig (line a 0 j.cols.toNat) m
    ∃ t, Board q w.vars j basis t c.out ∧ Holds q j orig out ∧ Mark c j orig (endRow j a) t ∧
      Seg find ks w (price c j) q.fallback s m q.fallback (slot t c.i (a+1).toUInt64) out := by
  have open_ := openRow (ks:=ks) (m:=m) c frame u lt
  have tf := col_key c frame 0
  have key := bound c.inner frame.size
  have path := columns_ (ks:=ks) (b:=0) (k:=j.cols.toNat-1) c tf h gap lt (by rw [other c.distinct.symm,u]) (written key) (by omega)
  rw [show j.cols.toNat-1+1=j.cols.toNat by omega] at path
  obtain ⟨t,board,live,words,mid⟩ := path
  have fin := bump (ks:=ks) (m:=applyEdits c j orig (line a 0 j.cols.toNat) m) c board (slot_row c words)
  exact ⟨t,board,live,words,combine (open_.then_ mid) fin (by unfold price;omega)⟩

end ViveProofs.Renderer.Views.Rectangle
