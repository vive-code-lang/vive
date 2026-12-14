-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Access
import ViveProofs.Libraries.IndexedSort.Words

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects (Window)

/-- A validated sort body, its two element operations and its
    generated structural comparison. -/
structure Sorter (p : Checked) (q : CheckedProc) (shape : ObjectShape) (ord : Order Value) where
  kernel : Kernel p q
  workers : Workers kernel shape
  compares : ∀ pol, Comparator p pol workers.reference.proc shape ord

def word? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Sorter p q (.scalar .word) Words.order) := do
  let g ← kernel? p q
  let workers ← workers? g (.scalar .word)
  let cmp ← body? workers.reference.proc Words.code 2
  return ⟨g,workers,fun _ => Words.comparator cmp.down⟩

variable {w : Window} (c : Sorter p q w.shape o)

theorem Sorter.run (c : Sorter p q w.shape o) (backing : w.storable m) (size : w.n < UInt64.size) :
    Produces p pol (Machine.frame q (input w)) m (fun ok out t => out = input w ∧ Outcome w o m ok t) :=
  c.workers.run backing size (c.compares pol)

namespace Words

def window (v : ByteView) : Window := ⟨.scalar .word,v⟩

def contents (v : ByteView) (m : Memory) (i : Nat) := ObjectCodec.gather m.regions[v.region]! (v.start+i*8) 8

theorem get (v : ByteView) : (window v).get m i = some (.word (contents v m i)) := by
  unfold Window.get Window.offset Window.width window
  rw [read,ObjectShape.layout.eq_def]
  rfl

structure Correct (v : ByteView) (m t : Memory) : Prop where
  confined : (window v).confined m t
  permutation : Permutation v.length (contents v m) (contents v t)
  ascending : ∀ i j, i ≤ j → j < v.length → contents v t i ≤ contents v t j

theorem outcome (h : Outcome (window v) Words.order m ok t) : ok = true ∧ Correct v m t := by
  have valid := h.success.mpr (.inr (by intro i _; rw [get]; simp))
  obtain ⟨f,g,fg,gf,inside,outside,perm⟩ := h.permutation
  refine ⟨valid,h.confined,⟨f,g,fg,gf,inside,outside,?_⟩,?_⟩
  · intro i
    have values := perm i
    rw [get,get] at values
    exact Value.word.inj (Option.some.inj values)
  · intro i j less hi
    exact UInt64.le_iff_toNat_le.mpr (h.ordered valid i j less hi _ _ (get v) (get v))

theorem run (c : Sorter p q (.scalar .word) Words.order)
    (backing : (window v).storable m) (size : v.length < UInt64.size) :
    ∃ fuel t, Returns p pol fuel (Machine.frame q #[some (.byteView v)]) m true #[some (.byteView v)] t ∧
      Correct v m t := by
  obtain ⟨fuel,ok,_,t,ran,rfl,result⟩ := c.run (pol := pol) backing size
  obtain ⟨rfl,done⟩ := outcome result
  exact ⟨fuel,t,ran,done⟩

end Words

end ViveProofs.Libraries.IndexedSort
