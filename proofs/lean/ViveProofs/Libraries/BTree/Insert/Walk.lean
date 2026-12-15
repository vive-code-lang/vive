-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Scan
import ViveProofs.Libraries.BTree.Insert.Before

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {w : Indices} {x : Entry.Needle v} {r : Row}

private theorem enter (g : Layout p q v.projection) (next : Loop p pol q m x root h)
    (b : Block w a (h+1) r) (pool : Pool w (outside++(r.part a).pages) s) (size : 20*(v.cells.size/4+3) ≤ w.size)
    (stock : Allowance w outside (r.part a) v.cells.size) (small : r.count<9) (order : Binds v.toStore lo r.slots)
    (low : i ≤ r.count) (range : Entry.Window x (lo+r.start i) (lo+r.stop i)) :
    Runs p pol q m 41 (focus x root w s a i) (post x root w outside (r.part a) (h+2) lo m) := by
  obtain ⟨_,_,kid⟩ := (b.kids i low).1.unpack
  have := b.hdr.size
  have := pool.width
  have := kid.hdr.size
  have bound : w.map (r.child i).addr ≤ 9 := kid.hdr.count ▸ kid.hdr.bound
  intro frame
  refine At.bin (g.body.site 41) (add a 10) rfl ?_
  refine At.bin (g.body.site 42) (add (a+10) i) rfl ?_
  refine Indices.load (g.body.site 43) w (i:=a+10+i) rfl rfl (by omega) (by omega) ?_
  rw [b.read.child i low (by omega)]
  refine Indices.load (g.body.site 44) w (i:=(r.child i).addr) rfl rfl (by omega) (by omega) ?_
  refine Resident.testEq (g.body.site 45) (j:=9) rfl rfl (w.sized _) (by decide) ?_ ?_
  · intro hit
    let point := site a r i s
    obtain ⟨c,l,k,t,eq,src⟩ := full b low small hit s
    change r=c.wrap (.one (Merge.child point l k t)) at eq
    change Split.Full w point c h l k t at src
    have tree : r.part a=Merge.tree point c l k t := congrArg (fun u : Row => u.part a) eq
    have keys : Binds v.toStore lo (r.part a).slots := order
    have choose := beforeChild g next src rfl (tree ▸ pool) size (tree ▸ stock) (tree ▸ keys) (eq ▸ range)
    rw [←tree] at choose
    exact At.rebase choose rfl
  intro spare
  exact At.rebase (step (pos:=i) g next b pool size stock order low (by omega) range) rfl

theorem walk (g : Layout p q v.projection) (x : Entry.Needle v) (root h : Nat) : Loop p pol q m x root h := by
  induction h with
  | zero =>
    intro w r a s outside lo pos b pool _ _ small order window
    exact scan g b pool small order window (fun on => (on rfl).elim)
  | succ h next =>
    intro w r a s outside lo pos b pool size stock small order window
    exact scan g b pool small order window (fun _ _ low range => enter g next b pool size stock small order low range)

end ViveProofs.Libraries.BTree.Insert
