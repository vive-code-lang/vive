-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Leaf.Model
import ViveProofs.Libraries.BTree.Repack.Pop
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree.Repack.Leaf

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

theorem loop (g : Layout q) (x : Source) (w : Indices) (high : a+n < w.size) (fit : w.size < UInt64.size)
    (last : lo+n ≤ x.data.n) (done : Runs p pol q m P 26 (x.pending (entries x.data a lo w n) top lo next)) :
    Runs p pol q m P 15 (x.active w top (lo+n) next a n 0) := by
  induction n generalizing w with
  | zero =>
    intro s
    refine At.test (g.down.site 15) true rfl ?_
    exact At.rebase done rfl
  | succ n ih =>
    intro s
    have live : lo+n < x.data.n := by omega
    let b := x.active w top (lo+(n+1)) next a (n+1) 0 s
    refine testZero (g.down.site 15) (show n+1 < UInt64.size by omega) rfl (by omega) ?_
    intro _
    refine At.rebase (patch:=fun _ => Pop.before x (lo+n) b) (fun _ => ?_) rfl
    refine Pop.worker g false x b live ?_
    refine At.bin (g.down.site 22) (add a (n+1)) rfl ?_
    refine Indices.store (j:=x.data.slot (lo+n)) (g.down.site 23) w rfl rfl rfl high (by omega) ?_
    refine At.bin (g.down.site 24) (dec n) rfl ?_
    refine At.jump (g.down.site 25) ?_
    let out := w.write (a+(n+1)) (x.data.slot (lo+n))
    have size : out.size = w.size := Indices.size_write
    exact At.rebase (ih out (by omega) (by omega) (by omega) done) rfl

theorem worker (g : Layout q) (x : Source) (sp : Space w a top n) (ok : Size a 0 n) (last : lo+n ≤ x.data.n)
    (done : ∀ out stop, Built x.data w a top lo n 0 out stop → Runs p pol q m P 26 (x.pending out stop lo next)) :
    Runs p pol q m P 11 (x.active w top (lo+n) next a n 0) := by
  intro s
  have hi := sp.full
  have fits := sp.fit
  have narrow := ok.high
  let init := header w a n
  have size : init.size = w.size := by simp [init,header]
  refine At.test (g.down.site 11) true rfl ?_
  refine Indices.store (i:=a) (j:=n) (g.down.site 12) w rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.down.site 13) (add a 10) rfl ?_
  refine Indices.store (i:=a+10) (j:=0) (g.down.site 14) (w.write a n) rfl rfl rfl
    (by rw [Indices.size_write];omega) (by omega) ?_
  have tail := done _ _ (built x.data w sp ok last)
  exact At.rebase (loop g x init (by omega) (by omega) last tail) rfl

end ViveProofs.Libraries.BTree.Repack.Leaf
