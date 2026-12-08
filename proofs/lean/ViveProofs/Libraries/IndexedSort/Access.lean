-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Objects
import ViveProofs.Libraries.IndexedSort.Elements

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects (Window)

/-- A comparison worker on references to successfully decoded values.
    The result is 0 for a pair to be exchanged by insertion and nonzero
    for a pair already ordered. -/
def Comparator (p : Checked) (pol : RunPolicy) (q : CheckedProc) (sh : ObjectShape) (ord : Order Value) :=
  ∀ x y, Window.Loaded sh x → Window.Loaded sh y → ∀ m, ∃ fuel r,
    Returns p pol fuel (Machine.frame q (pair x y 1)) m true (pair x y r) m ∧ Three ord x y r

structure Workers (g : Kernel p q) (sh : ObjectShape) : Type where
  layout : ViveProofs.Objects.Law sh
  same : g.h.shape = sh
  cmp : Body g.h.cmp.proc (cmpCode g.h.shape g.h.reference.name) 6
  swapAt : Body g.h.swapAt.proc (swapCode g.h.shape) 4

abbrev Workers.reference {g : Kernel p q} (_h : Workers g sh) := g.h.reference

def workers? [DecidableEq Instr] (g : Kernel p q) (sh : ObjectShape) : Option (Workers g sh) := do
  let layout ← Objects.inspect sh
  let cmp ← body? g.h.cmp.proc (cmpCode g.h.shape g.h.reference.name) 6
  let swapAt ← body? g.h.swapAt.proc (swapCode g.h.shape) 4
  if same : g.h.shape = sh then return ⟨layout.down,same,cmp.down,swapAt.down⟩
  else none

def shape? (g : Kernel p q) : Option ObjectShape := some g.h.shape

section

variable {w : Window} {g : Kernel p q} {o : Order Value} {fit : w.n < UInt64.size} {initial : Memory}
  (h : Workers g w.shape)

private theorem Workers.access (backing : w.storable initial) (cmp : Comparator p pol h.reference.proc w.shape o) :
    Access p pol g.h (model w o initial fit) := by
  obtain ⟨sh, data⟩ := w
  have layout : g.h.shape = sh := h.same
  subst sh
  let w : Window := ⟨g.h.shape,data⟩
  refine ⟨h.cmp,h.swapAt,backing.2,fit,fun hit => hit,?_,?_,?_⟩
  · intro m i ready inside bad
    exact ⟨i,inside,(ready.2 i).mp bad⟩
  · intro m i j x y hx hy
    change w.get m i = some x at hx
    change w.get m j = some y at hy
    obtain ⟨fuel,r,ran,ordered⟩ := cmp x y (w.loaded hx) (w.loaded hy) m
    refine ⟨fuel,r,ran,?_⟩
    change Three (Cell.order o) (element i (w.get m i)) (element j (w.get m j)) r
    rw [hx,hy]
    exact ⟨ordered.valid,ordered.left,ordered.right⟩
  · intro m i j x y valid left right hx hy
    change w.get m i = some x at hx
    change w.get m j = some y at hy
    obtain ⟨frame,after⟩ := w.exchanged h.layout ⟨valid.1.valid backing.1,backing.2⟩ left right hx hy
    obtain ⟨same,bad⟩ := changed w hx hy after
    refine ⟨⟨valid.1.trans frame,fun k => (bad k).trans (valid.2 k)⟩,same,?_⟩
    exact (after j).trans (by by_cases hit : j = i <;> simpa [hit] using hx)

def input (w : Window) : Slots := #[some (.byteView w.view)]

/-- The typed storage law and the pure comparator discharge every
    element-access premise. The comparator sees only loaded values. -/
theorem Workers.run (backing : w.storable m) (size : w.n < UInt64.size)
    (cmp : Comparator p pol h.reference.proc w.shape o) :
    Produces p pol (Machine.frame q (input w)) m
      (fun ok out t => out = input w ∧ Outcome w o m ok t) := by
  have access := h.access (fit := size) backing cmp
  have exec := g.run access (m := m) ⟨rfl,rfl⟩ ⟨.refl,fun _ => Iff.rfl⟩
  apply exec.weaken
  rintro ok out t ⟨same,hold,permit,proof⟩
  exact ⟨same,outcome w hold permit proof⟩

end

end ViveProofs.Libraries.IndexedSort
