-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Activate
import ViveProofs.Libraries.BTree.Insert.Grow.Worker

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

theorem Available.width (state : Available v) : v.root < UInt64.size := by
  rcases state.index with zero|⟨_,_,_,tree⟩
  · rw [zero.root];decide
  have := (tree.root.live.addr (by omega)).1.size
  have := v.words
  rw [←tree.addr]
  omega

private theorem grown (g : Layout p q v.projection) (state : Available v) (atCap : v.n=v.cells.size)
    (absent : x.rank=none) (cap : Grow.possible v) (out : Grow.Receipt v pol m true (Grow.entries v cap) after) :
    Runs p pol q after 13 (staged x (Grow.entries v cap)) (spec x pol m) := by
  let u := Grow.entries v cap
  obtain ⟨t,h,s,shape⟩ := Grow.installed cap state
  have run := admit g (.enlarged atCap absent cap out) shape
  change Runs _ _ _ _ 16 (staged x (Grow.install u)) _ at run
  have bound : u.root<UInt64.size := state.width
  intro frame
  refine Resident.testEq (g.body.site 13) (j:=0) rfl rfl bound (by decide) ?_ ?_
  · intro fresh
    rw [Grow.install,if_pos fresh] at run
    refine At.set (g.body.site 14) 20 rfl ?_
    refine At.set (g.body.site 15) 40 rfl ?_
    exact At.rebase run rfl
  intro old
  rw [Grow.install,if_neg old] at run
  exact run frame

def atCap (x : Entry.Needle v) (frame : Bank) := (staged x v frame).set 11 (reg v.cells.size)

theorem enlarge (g : Layout p q v.projection) (state : Available v) (packed_ : v.n=v.cells.size) (miss : x.rank=none) :
    Runs p pol q m 12 (atCap x) (spec x pol m) := by
  obtain ⟨_,ok,_,after,run,u,rfl,out⟩ := Grow.worker (pol:=pol) (m:=m) g.grow v
  let edit := fun b : Bank => ((b.set 3 u.nodes.slot).set 5 u.links.slot).set 4 (some u.entries)
  intro frame
  refine At.call g.links.grow (g.body.site 12) edit run rfl (Resident.restore_three rfl) ?_
  cases ok with
  | false =>
    have no := refuse g (.denied packed_ miss out)
    cases out <;>exact At.rebase no rfl
  | true =>
    cases out with
    | done cap a b c => exact At.rebase (grown g state packed_ miss cap (.done cap a b c)) rfl

end ViveProofs.Libraries.BTree.Insert
