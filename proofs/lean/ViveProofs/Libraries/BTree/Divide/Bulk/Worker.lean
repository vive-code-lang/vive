-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Course

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort Traversal
variable {v small : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def threshold (v : Arena) := (v.n/8)*3

private theorem walk (g : Layout p q) (x : Entry.Needle v) (ready : Insert.Available v)
    (buf : Buffer (moving x) small) (on : v.n≠0) (enough : threshold v≤(moving x).n) :
    Runs p pol q m (post x small m) 6 (waiting x small ⟨small.nodes,0⟩ v.links) := by
  obtain ⟨_,_,_,stock⟩ := live ready on
  obtain ⟨_,slots⟩ := ready.slots
  obtain ⟨z,root⟩ := shape v stock.toPlaced.valid
  let r := region v small.nodes.size
  let t := Tape.mk small.nodes 0
  have blank : r.Ready t (r.rest 0 v.n) := ⟨small.words,Nat.le_refl _,.empty (Nat.zero_le _)⟩
  have width : 0<v.n → r.space t z := by
    intro h
    change 0+2*z≤small.nodes.size
    have bound := Traversal.reserve v root
    simp only [needed,depthWords,h,↓reduceIte] at bound
    have := buf.space
    unfold threshold at enough
    omega
  obtain ⟨_,out,ran,valid,edit⟩ := Spine.worker (pol:=pol) (m:=m) g.walk r t (from_root root) blank width
  have next := course (pol:=pol) (m:=m) g x buf slots stock.reserved valid edit.toSame
  intro s
  refine At.borrow (g.body.site 6) v.table rfl ?_
  refine At.set (g.body.site 7) v.root.toUInt64 rfl ?_
  refine At.call g.spine (g.body.site 8) (fun b => (b.set 33 out.path.slot).set 7 (reg out.used)) ran
    rfl (restore_pair rfl) ?_
  refine At.clear (g.body.site 63) 8 rfl ?_
  exact At.rebase next rfl

private theorem lower (x : Entry.Needle v) (up : Bool)
    (tag : readArg (packed 50 s) (.reg 3)=.ok up.toNat.toUInt64)
    (one : readArg (packed 50 s) (.reg 2)=.ok (side x up).n.toUInt64)
    (two : readArg (packed 50 s) (.reg 5)=.ok (side x (!up)).n.toUInt64) :
    runOp pol (packed 50 s) m (.select .eq 6 (.reg 3) (.lit 0) (.reg 2) (.reg 5)) =
      .ok ⟨true,packed 50 (s.put 6 x.place.toUInt64),m⟩ := by
  have zero : readArg (packed 50 s) (.lit 0)=.ok 0 := rfl
  have yes : IR.Cmp.eq.eval 0 0=true := rfl
  have no : IR.Cmp.eq.eval 1 0=false := rfl
  cases up <;> simp [runOp,zero,tag,yes,no,one,two,bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds] <;> rfl

private def start (x : Entry.Needle v) (small : Arena) :=
  ((((Bank.empty.set 0 (some v.object)).set 1 (some small.object)).set 2 (reg (moving x).n)).set 3
    (reg (high x).toNat)).set 4 (reg v.n)

theorem worker (g : Layout p q) (x : Entry.Needle v) (ready : Insert.Available v)
    (buf : Buffer (moving x) small) (on : v.n≠0) (enough : threshold v≤(moving x).n) :
    Produces p pol (Machine.frame q (args x v small)) m (post x small m) := by
  have initial := initialSlots (n:=5) (args x v small) (start x small) rfl (by
    intro i low
    simp [start,Bank.empty,Bank.set,show 0≠i by omega,show 1≠i by omega,show 2≠i by omega,
      show 3≠i by omega,show 4≠i by omega]) 45
  have kept_ : v.n.toUInt64-(moving x).n.toUInt64=(staying x).n.toUInt64 := by
    rw [remains,←moved]
    exact IndexedSort.subtract (by have := (moving x).last;omega)
  refine Produces.start g.body (n:=50) (s:=start x small) ?_ initial
  refine Records.unpack (g.body.site 0) (Pages.TakeSlot.parts v) rfl ?_
  refine Records.unpack (g.body.site 1) (Pages.TakeSlot.parts small) rfl ?_
  refine At.write (g.body.site 2) 41 0 rfl ?_
  refine At.bin (g.body.site 3) kept_ rfl ?_
  refine At.write (g.body.site 4) 6 x.place.toUInt64 (lower x (high x) rfl rfl rfl) ?_
  refine At.write (g.body.site 5) 7 0 rfl ?_
  exact At.rebase (fun _ => walk g x ready buf on enough Bank.empty) rfl

end ViveProofs.Libraries.BTree.Divide.Bulk
