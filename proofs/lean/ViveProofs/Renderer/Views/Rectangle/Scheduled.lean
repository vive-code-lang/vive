-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Source
import ViveProofs.Renderer.Views.Rectangle.Last

/-! The point order in the C traversal is the parsed tile or
    column order. Its last point overwrites the same temporary
    slots as the last point of the residual row-major loop. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle C.Views.Program
open Paint (slot)
variable {q : Plan} {j : Job} {orig m : Heap} {basis s : Slots}
variable {find : Resolver} {w : Worker} {ks : List Saved}
variable (c : Check find w q) (frame : Board q w.vars j basis s c.out) (h : Holds q j orig m)
variable (gap : C.Views.Rectangle.disjoint j.src j.dst)
include frame h gap

private theorem visit (pt : j.grid.bounds x) :
    ∃ t, Board q w.vars j basis t c.out ∧ Holds q j orig (edit c j orig m x) ∧ Mark c j orig x t ∧
      c.route.visit s m x = some (.more t (edit c j orig m x)) := by
  obtain ⟨start,run,tf,row_,col_⟩ := setup c frame x
  obtain ⟨t,v,k,at_,pass,_⟩ := more (ks:=[]) c tf h row_ col_ gap pt
  exact ⟨t,v,k,at_,by simp [Route.visit,run,pass]⟩

private theorem finalVisit (pts : List Point) (bounds : ∀ p ∈ pts++[x], j.grid.bounds p) :
    ∃ t, Board q w.vars j basis t c.out ∧ Mark c j orig x t ∧
      c.route.walk s m (pts++[x]) = some (.more t (applyEdits c j orig (pts++[x]) m)) := by
  induction pts generalizing s m with
  | nil =>
    obtain ⟨t,v,k,at_,pass⟩ := visit c frame h gap (bounds x (by simp))
    exact ⟨t,v,at_,by simp [Route.walk,pass,applyEdits]⟩
  | cons z zs ih =>
    obtain ⟨u,v,k,_,pass⟩ := visit c frame h gap (bounds z (by simp))
    obtain ⟨t,tf,hf,ok⟩ := ih v k (fun p h => bounds p (.tail _ h))
    exact ⟨t,tf,hf,by simpa [Route.walk,pass,applyEdits] using ok⟩

omit h gap in
private theorem finish (last : Mark c j orig j.grid.last s) (cols : 0<j.cols.toNat) :
    q.finish w.vars s m j = some ⟨q.exit,slot s c.i j.rows,m⟩ := by
  have idx := slot_next c last
  have bound_ : j.grid.last.col+1=j.cols.toNat := by simp only [Grid.last,Job.grid]; omega
  have next_ : readWord (slot s c.i j.rows) c.k = some j.cols := by
    rw [other c.distinct,idx,bound_];simp
  simp only [Plan.finish,Paint.storeSlot (key c.outer) (bound c.outer frame.size),Option.bind_eq_bind,Option.some_bind,
    Affine.samePut (key c.inner) next_,Option.pure_def]

omit gap in
theorem hot (active : C.Views.Rectangle.test q j i) :
    ∃ t, Board q w.vars j basis t c.out ∧ Mark c j orig j.grid.last t ∧
      c.route.run ⟨start,s,m⟩ j = some ⟨q.exit,slot t c.i j.rows,applyEdits c j orig j.grid.initial m⟩ := by
  have rows := UInt64.lt_iff_toNat_lt.mp active.2.1
  have cols := UInt64.lt_iff_toNat_lt.mp active.2.2.2.1
  have per := permutation j.grid c.order
  obtain ⟨pre,ps⟩ := corner j.grid rows cols c.order
  rw [ps] at per
  have all_ (x) (hx : x ∈ pre++[j.grid.last]) := member.mp (per.mem_iff.mp hx)
  obtain ⟨t,tf,mark,run⟩ := finalVisit c frame h active.2.2.2.2.1 pre all_
  have eq := reordered h active c.injective c.writes per all_
  refine ⟨t,tf,mark,?_⟩
  simp only [Route.run,ps,run,Option.bind_eq_bind,Option.some_bind,finish c tf mark cols]
  exact congrArg (fun b => some (Frame.mk q.exit (slot t c.i j.rows) b)) eq

omit gap in
theorem replay (start : readWord s c.i = some 0) (active : C.Views.Rectangle.test q j 0) :
    ∃ f, q.run find w ⟨l,s,m⟩ j = ⟨j.rows.toNat*price c j+1,some f⟩ ∧
      Passage find Packed.portable (j.rows.toNat*price c j+1) (.go w ⟨q.fallback,s,m⟩ ks) (.go w f ks) := by
  obtain ⟨u,uf,mark,pass⟩ := source (ks:=ks) c frame h active.2.2.2.2.1
    (UInt64.lt_iff_toNat_lt.mp active.2.2.2.1) start (UInt64.lt_iff_toNat_lt.mp active.2.1)
  obtain ⟨v,vf,owns,run⟩ := hot (start:=l) c frame h active
  rw [agree vf uf owns mark] at run
  exact ⟨_,by simp only [Plan.run,c.found,run,price,fee],pass⟩

end ViveProofs.Renderer.Views.Rectangle
