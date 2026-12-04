-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Step.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Step

private theorem remove_ (v : Arena) (c : Cursor) (ok : Residents v.toStore x c.cells) (mem : x.has i)
    (site : q.code[pc]? = some (.step (.stake src index dst) y z))
    (held : readIndexed (packed n u) src = .ok (x.length,c.cells))
    (at_ : readArg (packed n u) index = .ok (v.slot i).toUInt64)
    (next_ : At p pol q n y m
      ((u.set src (some (.indexed (x.next b).length (c.cells.set! (v.slot i) none)))).set dst (some (v.pair i))) P) :
    At p pol q n pc m u P := by
  have slot := v.toStore.slot_fit (ok.rank mem)
  refine At.advance site (ok:=true) ?_ next_
  simp [runOp,held,at_,UInt64.toNat_ofNat_of_lt' slot,ok.live_ mem,Interval.length_next,
    bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

theorem consume (g : Layout p q) (ok : Consuming v s x) (active : x.live)
    (t : Tape) (ready : (zone v b).Ready t ((x.next b).cut b)) (ch : (zone v b).Changed (s.side b) t)
    (u : Bank) : PC p pol q m v x s b 10 (found v x s b t u) := by
  let i := x.rank b
  let out := s.take b (v.slot i) t
  have member : x.has i := x.pick_in (d:=b) (by simp [Interval.pick,active,i])
  have effect : Effect v x s b out := by simp only [Effect,active,↓reduceIte]; exact ⟨t,rfl,ch⟩
  have close_ := finished (m:=m) (pol:=pol) g (ok.next active b ready ch) effect active
  refine remove_ (b:=b) v s ok.items member (g.body.site 10) rfl rfl ?_
  cases b
  · refine At.zero (g.body.site 11) 0 rfl (fun _ => ?_) (fun bad => (bad rfl).elim)
    refine At.write (g.body.site 12) 9 t.used.toUInt64 rfl (At.jump (g.body.site 13) ?_)
    exact At.rebase close_ rfl
  · refine At.zero (g.body.site 11) 1 rfl (fun _ => (by contradiction)) (fun _ => ?_)
    refine At.write (g.body.site 14) 10 t.used.toUInt64 rfl ?_
    exact At.rebase close_ rfl

end Step

end Into

end ViveProofs.Libraries.BTree
