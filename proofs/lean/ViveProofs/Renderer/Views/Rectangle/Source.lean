-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Line

/-! The last residual row leaves its column cursor at the width,
    its row cursor at the height and its sample slots at the corner. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle C.Views.Program
open Paint (slot)
variable {q : Plan} {j : Job} {orig m : Heap} {basis s : Slots}
variable {find : Resolver} {w : Worker} {ks : List Saved}

def strip (j : Job) (start n : Nat) := cross (List.range' start n) (List.range' 0 j.cols.toNat)

variable (c : Check find w q) (frame : Board q w.vars j basis s c.out) (h : Holds q j orig m)
variable (gap : C.Views.Rectangle.disjoint j.src j.dst) (pos : 0 < j.cols.toNat)
include frame h gap pos

private theorem rows_ (u : readWord s c.i = some (a : Nat).toUInt64) (size : a+(k+1)=j.rows.toNat) :
    let out := applyEdits c j orig (strip j a (k+1)) m
    ∃ t, Board q w.vars j basis t c.out ∧ Holds q j orig out ∧ Mark c j orig j.grid.last t ∧
      Seg find ks w ((k+1)*price c j) q.fallback s m q.fallback (slot t c.i j.rows) out := by
  have cast_ : j.rows.toNat.toUInt64 = j.rows := by simp
  induction k generalizing a s m with
  | zero =>
    obtain ⟨t,tf,hf,at_,pass⟩ := linearRow (ks:=ks) c frame h gap (by omega) u pos
    have eq : endRow j a = j.grid.last := by simp only [endRow,Grid.last,Job.grid,Point.mk.injEq,and_true];omega
    rw [eq] at at_
    have points : strip j a 1 = line a 0 j.cols.toNat := by simp [strip,cross,line,List.range']
    simp only [Nat.zero_add,points,Nat.one_mul]
    rw [show a+1=j.rows.toNat by omega,cast_] at pass
    exact ⟨t,tf,hf,at_,pass⟩
  | succ k ih =>
    obtain ⟨t,tf,hf,at_,pass⟩ := linearRow (ks:=ks) c frame h gap (by omega) u pos
    obtain ⟨v,h',k',out,reply⟩ := ih (a:=a+1) (row_key c tf _) hf (written (bound c.outer tf.size)) (by omega)
    have points : strip j a (k+1+1) = line a 0 j.cols.toNat ++ strip j (a+1) (k+1) := rfl
    simp only [points,applyEdits,List.foldl_append]
    exact ⟨v,h',k',out,combine pass reply (by simp only [Nat.succ_mul])⟩

theorem source (u : readWord s c.i = some 0) (rows : 0 < j.rows.toNat) :
    let out := applyEdits c j orig j.grid.initial m
    ∃ t, Board q w.vars j basis t c.out ∧ Mark c j orig j.grid.last t ∧
      Seg find ks w (j.rows.toNat*price c j+1) q.fallback s m q.exit (slot t c.i j.rows) out := by
  have h' := rows_ (ks:=ks) (a:=0) (k:=j.rows.toNat-1) c frame h gap pos u (by omega)
  rw [show j.rows.toNat-1+1=j.rows.toNat by omega] at h'
  obtain ⟨v,tf,_,mark,one⟩ := h'
  have end_ := outer (ks:=ks) (m:=applyEdits c j orig j.grid.initial m) (r:=j.rows.toNat) c (row_key c tf j.rows)
    (by simp [written (bound c.outer tf.size)]) (Nat.le_refl _)
  rw [if_neg (Nat.lt_irrefl _)] at end_
  exact ⟨v,tf,mark,combine one end_ (by omega)⟩

end ViveProofs.Renderer.Views.Rectangle
