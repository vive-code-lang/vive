-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Extreme.Code

namespace ViveProofs.Libraries.BTree.Pages.Extreme

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {w : Indices} {r : Row} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {last : Bool}

def selected (w : Indices) (root : Nat) (last : Bool) (f a : Nat) (r : Row) (s : Bank) :=
  (state w root last f a s).set 7 (reg (pos last r))

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (pc : Nat) (patch : Bank → Bank) (P : Post) :=
  ∀ s, At p pol q 13 pc m (patch s) P

theorem enter (g : Layout p q) (b : Block w a h r) (width : w.size < UInt64.size)
    (leaf : h=0 → Runs p pol q m 6 (selected w root last f a r) P)
    (more : h≠0 → Runs p pol q m 11 (selected w root last f a r) P) :
    Runs p pol q m 1 (state w root last f a) P := by
  have := b.hdr.size
  intro s
  refine Indices.load (g.body.site 1) w (i:=a) rfl rfl (by omega) (by omega) ?_
  rw [b.hdr.count]
  refine Resident.choose (g.body.site 2) (x:=last.toNat.toUInt64) (v:=0) (i:=0) (j:=r.count) rfl rfl rfl rfl ?_
  have branch : (if last.toNat.toUInt64=0 then 0 else r.count) = pos last r := by cases last <;> rfl
  rw [branch]
  refine At.bin (g.body.site 3) (add a 10) rfl ?_
  refine Indices.load (g.body.site 4) w (i:=a+10) rfl rfl (by omega) (by omega) ?_
  refine Resident.testEq (g.body.site 5) (j:=0) rfl rfl (w.sized _) (by decide) ?_ ?_
  · intro null
    have here : h=0 := by by_cases on : h=0;exact on;exact (b.edge on null).elim
    exact At.rebase (leaf here) rfl
  intro live
  exact At.rebase (more (fun off => live (b.hdr.marker off))) rfl

theorem leaf (g : Layout p q) (b : Block w a 0 r) (width : w.size < UInt64.size) (live : 0 < w.map a) :
    Runs p pol q m 6 (selected w root last f a r) (post root last w (r.part a) 1 f m) := by
  have := b.hdr.size
  have count_ := b.hdr.count
  have bound := b.hdr.bound
  have slots := b.kids.leaf.2
  let k := index last r.slots
  have low : k < r.count := by unfold k index; split <;> omega
  have sub : (pos last r).toUInt64 - last.toNat.toUInt64 = k.toUInt64 := by
    cases last with
    | false => change (0:UInt64)-0=0;decide
    | true =>
      change r.count.toUInt64 - (1:Nat).toUInt64 = (r.slots.length-1).toUInt64
      rw [slots,IndexedSort.subtract (by omega)]
  obtain ⟨_,_,_,_,ran,u,rfl,rfl,rfl,e⟩ := Leaf.worker (a:=a) (i:=k) (pol:=pol) (m:=m) g.leaf width (by omega) (by omega)
  obtain ⟨t,tree,hit⟩ := Leaf.correct (free:=f) b low e
  let slot := w.map (a+1+k)
  intro s
  refine At.bin (g.body.site 6) sub rfl ?_
  refine At.clear (g.body.site 7) 11 rfl ?_
  refine At.call g.erase (g.body.site 8) (fun s => (s.set 0 u.slot).set 11 (reg slot)) ran rfl (restore_pair rfl) ?_
  refine At.write (g.body.site 9) 4 slot.toUInt64 rfl ?_
  exact At.finish (g.body.site 10) (fields u root last f slot) rfl ⟨u,f,slot,t,[],rfl,rfl,rfl,tree,hit⟩

end ViveProofs.Libraries.BTree.Pages.Extreme
