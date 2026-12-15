-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Model

namespace ViveProofs.Libraries.BTree.Divide.Count

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

def continue_ (x : Entry.Needle v) (n : Nat) (up : Bool) (a i : Nat) (s : Bank) :=
  ((active x n up a s).set 13 (reg i)).set 18 (reg (a+10))

def cursor (x : Entry.Needle v) (n : Nat) (up : Bool) (a i j stop : Nat) (s : Bank) :=
  ((continue_ x n up a i s).set 21 (reg stop)).set 24 (reg j)

theorem edges (g : Layout p q v.projection) (b : Block v.nodes a (h+1) r) (bound : stop≤r.count+1)
    (start : first≤stop) (next : Runs p pol q m x 45 (continue_ x (n+(mass r stop-mass r first)) up a i)) :
    Runs p pol q m x 38 (cursor x n up a i first stop) := by
  have := b.hdr.bound
  have := b.hdr.size
  have := v.words
  let size := fun k => n+(mass r k-mass r first)
  have loop : ∀ fuel j, first≤j → j≤stop → stop≤j+fuel → Runs p pol q m x 38 (cursor x (size j) up a i j stop) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro j from_ to_ live frame
      refine At.lt (g.body.site 38) (i:=j) (j:=stop) (by omega) (by omega) rfl rfl ?_ ?_
      · intro more
        have low : j≤r.count := by omega
        obtain ⟨_,ran⟩ := Size.worker (pol:=pol) (m:=m) g.size (b.kids j low).1 (size j)
        have eq : size j+(r.child j).slots.length=size (j+1) := by
          have := increasing r from_
          unfold size
          rw [mass]
          omega
        rw [eq] at ran
        refine At.set (g.body.site 39) j.toUInt64 rfl ?_
        refine At.bin (g.body.site 40) (add (a+10) j) rfl ?_
        refine v.load (g.body.site 41) (i:=a+10+j) (by omega) (b.read.child j low (by omega)) rfl rfl ?_
        refine At.call g.count (g.body.site 42) (·.set 10 (reg (size (j+1)))) ran rfl (restore_set rfl) ?_
        refine At.bin (g.body.site 43) (add j 1) rfl ?_
        refine At.jump (g.body.site 44) ?_
        exact At.rebase (ih (fuel-1) (by omega) (j+1) (by omega) (by omega) (by omega)) rfl
      intro done
      have eq : j=stop := by omega
      subst j
      exact At.rebase next rfl
  simpa only [size,Nat.sub_self,Nat.add_zero] using loop (stop-first) first (by omega) start (by omega)

end ViveProofs.Libraries.BTree.Divide.Count
