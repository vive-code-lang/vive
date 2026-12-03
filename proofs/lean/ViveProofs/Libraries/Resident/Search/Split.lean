-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Search.Frame

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Search

def divided (w : Window) (xs : Storage) (c : Request) (lo hi budget l r : Nat) (b : Bank) :=
  ((state w xs c lo hi budget b).set 8 (reg l)).set 9 (reg r)

variable {w : Window} {c : Request} {g : Layout p} (more : Smaller g pol w m (hi-lo))
  (live : w.Valid xs) (in_ : Within lo hi c.rank) (limit : hi ≤ w.n) (fits : budget < UInt64.size)

include more live in_ limit fits in
theorem chooseSide (part : Split w.order key lo l r hi (w.read xs)) (b : Bank) :
    PC g pol 23 m (divided w xs c lo hi budget l r b) (post w xs c lo hi m) := by
  have low := part.start
  have mid := part.middle
  have high := part.stop
  have size := w.sized
  obtain ⟨min,max⟩ := in_
  let body := g.body
  refine testLE (body.site 23) (i := l) (j := c.rank) (by omega) (by omega) rfl rfl ?_ ?_
  · intro after
    refine At.lt (body.site 24) (i := c.rank) (j := r) (by omega) (by omega) rfl rfl ?_ ?_
    · intro before
      exact At.finish (body.site 32) (args w xs c) rfl
        ⟨xs,rfl,rfl,live,by simp,.same,fun _ => AtRank.middle part ⟨after,before⟩⟩
    · intro goRight
      have next := more c r hi budget xs live ⟨by omega,max⟩ limit fits (by omega)
      refine At.write (body.site 27) 12 r.toUInt64 rfl ?_
      refine At.drop (body.site 28) l.toUInt64 rfl rfl ?_
      refine At.drop (body.site 29) r.toUInt64 rfl rfl (At.jump (body.site 30) ?_)
      apply At.weaken (At.rebase next rfl)
      rintro ok out t ⟨ys,fields,mem,valid,permit,ranked⟩
      exact ⟨ys,fields,mem,valid,permit,Selection.right part ranked⟩
  · intro goLeft
    have next := more c lo l budget xs live ⟨min,goLeft⟩ (by omega) fits (by omega)
    refine At.write (body.site 25) 13 l.toUInt64 rfl (At.jump (body.site 26) ?_)
    refine At.drop (body.site 28) l.toUInt64 rfl rfl ?_
    refine At.drop (body.site 29) r.toUInt64 rfl rfl (At.jump (body.site 30) ?_)
    apply At.weaken (At.rebase next rfl)
    rintro ok out t ⟨ys,fields,mem,valid,permit,ranked⟩
    exact ⟨ys,fields,mem,valid,permit,Selection.left part ranked⟩

variable (accepts : g.engine.Accepts w)

include more live in_ limit fits accepts in
theorem quick (b : Bank) :
    PC g pol 13 m (state w xs c lo hi budget b) (post w xs c lo hi m) := by
  let e := g.engine
  have nonempty : lo < hi := Nat.lt_of_le_of_lt in_.1 in_.2
  obtain ⟨_,_,_,_,ran,ys,bounds,rfl,rfl,rfl,valid,edits,split⟩ := Partition.run e accepts live limit nonempty
  refine At.call e.partition (g.body.site 13) (Partition.update w ys bounds 8 9) ran rfl (by exact Nat.le_refl 8)
    (restore_three (by simp) (by simp) (by simp) rfl) ?_
  cases bounds with
  | none => exact refused g valid split edits rfl
  | some bounds =>
    obtain ⟨l,r⟩ := bounds
    obtain ⟨key,part⟩ := split
    refine At.jump (g.body.site 14) (before ?_ edits)
    exact At.rebase (chooseSide more valid in_ limit fits part) rfl

def center (w : Window) (xs : Storage) (c : Request) (lo hi last mid : Nat) (b : Bank) :=
  ((state w xs c lo hi 0 b).set 10 (reg last)).set 17 (reg mid)

include more live in_ limit accepts in
theorem splitAt (center_ : Within lo hi pivot) (b : Bank) :
    PC g pol 21 m (center w xs c lo hi last pivot b) (post w xs c lo hi m) := by
  let e := g.engine
  obtain ⟨_,_,_,_,ran,ys,bounds,rfl,rfl,rfl,valid,edits,split⟩ := PartitionAt.run e accepts live limit center_
  refine At.call e.partitionAt (g.body.site 21) (Partition.update w ys bounds 8 9) ran rfl (by exact Nat.le_refl 9)
    (restore_three (by simp) (by simp) (by simp) rfl) ?_
  cases bounds with
  | none => exact refused g valid split edits rfl
  | some bounds =>
    obtain ⟨l,r⟩ := bounds
    refine At.drop (g.body.site 22) last.toUInt64 rfl rfl (before ?_ edits)
    exact At.rebase (chooseSide (budget := 0) more valid in_ limit (by decide) split) rfl

end Search

end ViveProofs.Libraries.Resident
