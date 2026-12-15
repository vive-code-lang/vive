-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Collect.Code
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Passes

namespace ViveProofs.Libraries.BTree.Divide.Collect

open Vive.Core Reference Library IndexedSort
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private theorem offset (g : Layout p q) (x : Slice v) (up : Bool) (lt : k<x.n)
    (two : readArg (packed 20 s) (.reg 2)=.ok x.n.toUInt64)
    (three : readArg (packed 20 s) (.reg 3)=.ok up.toNat.toUInt64)
    (ten : readArg (packed 20 s) (.reg 10)=.ok k.toUInt64)
    (next : ∀ t, At p pol q 20 11 m ((s.set 19 t).set 18 (reg (x.pos up k))) P) :
    At p pol q 20 6 m s P := by
  cases up
  · refine Resident.testEq (i:=0) (j:=0) (g.body.site 6) three rfl (by decide) (by decide) ?_ (by omega)
    intro _
    refine At.set (g.body.site 7) k.toUInt64 ten (At.jump (g.body.site 8) ?_)
    exact At.rebase (fun _ => next (s 19)) rfl
  refine Resident.testEq (i:=1) (j:=0) (g.body.site 6) three rfl (by decide) (by decide) (by omega) ?_
  intro _
  refine At.bin (g.body.site 9) (IndexedSort.subtract (Nat.le_of_lt lt)) ?_ ?_
  · rw [two,ten];rfl
  refine At.bin (g.body.site 10) (IndexedSort.subtract (show 1≤x.n-k by omega)) rfl ?_
  exact next _

theorem write (g : Layout p q) (x : Entry.Needle v) (u : Arena)
    (fill : (moving x).Fill (high x) k cells) (lt : k<(moving x).n)
    (more : ∀ data, (moving x).Fill (high x) (k+1) data → Runs p pol q m P 3 (active x u w l stop (k+1) data)) :
    Runs p pol q m P 5 (fun s => (active x u w l stop k cells s).set 17
      (some (v.pair ((moving x).start+(moving x).pos (high x) k)))) := by
  let j := (moving x).pos (high x) k
  let pair := v.pair ((moving x).start+j)
  let data := cells.set! j (some pair)
  have room : cells[j]?=some none := fill.open_ lt
  have fits : j<UInt64.size := Nat.lt_trans ((moving x).low _ lt) (moving x).fit
  intro s
  let bank := ((active x u w l stop k cells s).set 16 (some pair))
  refine Resident.Stable.move (g.body.site 5) (val:=pair) rfl ?_
  refine At.rebase (fun _ => offset (s:=bank) g (moving x) (high x) lt rfl rfl rfl ?_) rfl
  intro t
  let b := (bank.set 19 t).set 18 (reg j)
  let out := (b.set 16 none).set 5 (some (.indexed (k+1) data))
  have held : readIndexed (packed 20 b) 5=.ok (k,cells) := rfl
  have index : readArg (packed 20 b) (.reg 18)=.ok j.toUInt64 := rfl
  have item : liveAt (packed 20 b) 16=.ok pair := rfl
  refine At.advance (s:=b) (g.body.site 11) (ok:=true) (t:=out) (after:=m) ?_ ?_
  · simp [runOp,held,index,item,UInt64.toNat_ofNat_of_lt' fits,room,out,data,
      bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]
  refine At.bin (g.body.site 12) (add k 1) rfl (At.jump (g.body.site 13) ?_)
  exact At.rebase (more data (fill.put lt)) rfl

end ViveProofs.Libraries.BTree.Divide.Collect
