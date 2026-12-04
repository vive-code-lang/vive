-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Point

/-! Steps at the header, reset, and update labels of a residual
    rectangle. A comparison consumes exactly one label. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle C.Views.Program
open Paint (slot)
variable {q : Plan} {j : Job} {x : Point} {orig m : Heap} {basis s : Slots}
variable {find : Resolver} {w : Worker} {ks : List Saved}

abbrev Seg (find : Resolver) (ks : List Saved) (w : Worker) (cost : Nat) (at_ : String) (s : Slots) (m : Heap)
    (to_ : String) (t : Slots) (b : Heap) :=
  Passage find Packed.portable cost (.go w ⟨at_,s,m⟩ ks) (.go w ⟨to_,t,b⟩ ks)

theorem combine (p : Seg find ks w cost_ a s m b u n) (q : Seg find ks w k b u n c v o) (eq : k+cost_ = count) :
    Seg find ks w count a s m c v o := eq ▸ p.then_ q

private theorem decision {i : Nat} {n : UInt64} (hit : w.fetch l = some (C.Views.Rectangle.gate ptr limit enter_ exit_))
    (key_ : word? w.vars ptr = some id_) (read : readWord s id_ = some i.toUInt64)
    (bound_ : word limit w.vars s = some n) (inside : i ≤ n.toNat) :
    Seg find ks w 1 l s m (if i < n.toNat then enter_ else exit_) s m := by
  have a := cell key_ read
  obtain ⟨idx,pos,v⟩ := Option.bind_eq_some.mp bound_
  have b := cell pos v
  have lt := condition ((asWord a).lt (asWord b))
  have cnt : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt inside n.toNat_lt)
  simp only [UInt64.lt_iff_toNat_lt,cnt] at lt
  unfold C.Views.Rectangle.gate Counted.operand at hit
  refine .step (Mapping.localRow hit (by simp)) ?_
  rw [Mapping.decision hit,lt]
  simp only [Option.elim_some,decide_eq_true_eq]
  exact .done

private theorem assign (hit : w.fetch l = some (.assign p e k)) (dst : target q w.vars p = some id_)
    (size : w.vars.length ≤ s.size) (arg : Workers.WordVal (lookup w.vars s) e v) :
    Seg find ks w 1 l s m k (slot s id_ v) m := by
  refine .step (Mapping.localRow hit (by simp)) ?_
  rw [Mapping.assignment hit]
  simp only [C.Views.Mapping.compute,integer arg,Option.some_bind,Paint.storeSlot (key dst) (bound dst size)]
  exact .done

variable (c : Check find w q) (frame : Board q w.vars j basis s c.out)
include c frame

theorem outer (pos : readWord s c.i = some (r : Nat).toUInt64) (le : r ≤ j.rows.toNat) :
    Seg find ks w 1 q.fallback s m (if r < j.rows.toNat then c.route.reset else q.exit) s m :=
  decision c.labels.1 (key c.outer) pos frame.rows le

theorem openRow (pos : readWord s c.i = some (r : Nat).toUInt64) (live : r < j.rows.toNat) :
    Seg find ks w 2 q.fallback s m c.route.header (slot s c.k 0) m := by
  have head := outer (ks:=ks) (m:=m) c frame pos (Nat.le_of_lt live)
  rw [if_pos live] at head
  exact head.then_ (assign c.labels.2.1 c.inner frame.size (Mapping.literal 0))

theorem inner (pos : readWord s c.k = some (k : Nat).toUInt64) (le : k ≤ j.cols.toNat) :
    Seg find ks w 1 c.route.header s m (if k < j.cols.toNat then c.route.entry else c.route.update) s m :=
  decision c.labels.2.2.1 (key c.inner) pos frame.cols le

theorem bump (pos : readWord s c.i = some (r : Nat).toUInt64) :
    Seg find ks w 2 c.route.update s m q.fallback (slot s c.i (r+1).toUInt64) m := by
  have expr : Workers.WordVal (lookup w.vars s) (.binary .add (Counted.operand q.outer) (Counted.constant 1)) (r+1).toUInt64 := by
    rw [show (r+1).toUInt64 = r.toUInt64+1 by simp]
    exact (eval_binary _ (cell (key c.outer) pos) (Mapping.literal 1)).trans (Words.add ..)
  have put := assign (ks:=ks) (m:=m) (find:=find) c.labels.2.2.2.1 c.outer frame.size expr
  exact put.then_ (jump c.labels.2.2.2.2.1)

abbrev fee (c : Check find w q) := cost c.route.body + 1

theorem take (h : Holds q j orig m)
    (row_ : readWord s c.i = some x.row.toUInt64) (col_ : readWord s c.k = some x.col.toUInt64)
    (gap : C.Views.Rectangle.disjoint j.src j.dst) (live : j.grid.bounds x) :
    ∃ t, Board q w.vars j basis t c.out ∧ Holds q j orig (edit c j orig m x) ∧ Mark c j orig x t ∧
      Seg find ks w (fee c) c.route.header s m c.route.header t (edit c j orig m x) := by
  have low : x.col < j.cols.toNat := live.2
  have test_ := inner (ks:=ks) (m:=m) c frame col_ (Nat.le_of_lt low)
  rw [if_pos low] at test_
  obtain ⟨u,b,k,words,_,row⟩ := more (ks:=ks) c frame h row_ col_ gap live
  exact ⟨u,b,k,words,test_.then_ row⟩

end ViveProofs.Renderer.Views.Rectangle
