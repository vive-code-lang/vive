-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeKeys.Model

/-! The membership loop borrows each resident of a physical run
    until the selected equality worker reports a match. -/
namespace ViveProofs.Libraries.Authored.DequeKeys.Scan
open Vive.Core Reference Library IndexedSort

def code (equal : String) : List Instr :=
  [.step (.bin .add 6 (.reg 2) (.reg 3)) 1 1,
   .step (.set 8 (.reg 2)) 2 2,
   .step (.cmp .lt (.reg 8) (.reg 6)) 3 13,
   .step (.set 7 (.reg 8)) 4 4,
   .step (.borrowCell 5 0 (.reg 8)) 5 15,
   .step (.set 4 (.lit 1)) 6 6,
   .step (.call equal [] [5,1,4] []) 7 7,
   .step (.drop 5) 8 8,
   .step (.cmp .eq (.reg 4) (.lit 1)) 9 10,
   .ret true,
   .step (.drop 4) 11 11,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 12 12,
   .jump 2,
   .step (.set 4 (.lit 0)) 14 14,
   .ret true,.ret false]

abbrev Worker := Slices.Keyed .equality code 4
def inspect := Slices.Keyed.inspect .equality code 4 6
def args (r : Query k) (w : Run r.ring) (out : Option Value) : Slots :=
  #[ref r.ring.storage,ref r.needle,reg w.base,reg w.size,out]
def found (r : Query k) (w : Run r.ring) := ∃ i, i < w.size ∧ r.match_ (w.offset+i)

variable (g : Worker rs p q ty) (r : Query g.key) (w : Run r.ring)

private def state (i : Nat) (s : Bank) : Bank
  | 0 => ref r.ring.storage | 1 => ref r.needle | 2 => reg w.base | 3 => reg w.size
  | 4 | 5 => none | 6 => reg (w.base+w.size) | 8 => reg (w.base+i) | j => s j

private theorem loop (i : Nat) (low : i ≤ w.size) (miss : ∀ j, j < i → ¬r.match_ (w.offset+j)) (s : Bank) :
    At p r.policy q 9 2 r.mem (state g r w i s) (Slices.decision (args r w) r.mem (found r w)) := by
  let b := g.body
  have fits := Nat.lt_of_le_of_lt w.physical r.valid.fits.1
  refine At.lt (b.site 2) (show w.base+i < 2^64 by omega) fits rfl rfl ?_ ?_
  · intro more
    have inside : i < w.size := by omega
    have valid : w.offset+i < r.ring.len := by have := w.logical; omega
    refine At.set (b.site 3) (w.base+i).toUInt64 rfl ?_
    refine r.fetch (b.site 4) valid rfl (by rw [w.position i inside]; rfl) ?_
    refine At.set (b.site 5) 1 rfl ?_
    refine g.invoke (b.site 6) (r.all _ valid) r.ready rfl (fun _ => rfl) ?_
    intro value cmp
    have eq : value = 1 ↔ r.match_ (w.offset+i) :=
      cmp.tied.trans (StructuralKeys.Plan.stream_iff (r.all _ valid) r.ready).symm
    refine Resident.dropRef (b.site 7) (r.ring.at_ (w.offset+i)) rfl ?_
    refine At.eq (b.site 8) value rfl ?_ ?_
    · intro hit
      have present : found r w := ⟨i,inside,eq.mp hit⟩
      rw [hit]
      exact At.finish (b.site 9) (args r w (word 1)) rfl ⟨true,rfl,rfl,rfl,by simp [present]⟩
    · intro diff
      have missed : ∀ j, j < i+1 → ¬r.match_ (w.offset+j) := by
        intro j hj
        by_cases same : j=i
        · subst j; exact fun h => diff (eq.mpr h)
        · exact miss j (by omega)
      refine At.drop (b.site 10) value rfl ?_
      refine At.bin (b.site 11) (inc (w.base+i)) rfl (At.jump (b.site 12) ?_)
      exact At.rebase (loop (i+1) inside missed) rfl
  · intro done
    have absent : ¬found r w := by rintro ⟨j,hj,h⟩; exact miss j (by omega) h
    refine At.set (b.site 13) 0 rfl ?_
    exact At.finish (b.site 14) (args r w (word 0)) rfl ⟨false,rfl,rfl,rfl,by simp [absent]⟩
termination_by w.size-i

theorem run : Slices.Decides p r.policy q r.mem (args r w) (found r w) := by
  apply Slices.decideResult
  let s := (((Bank.empty.set 0 (ref r.ring.storage)).set 1 (ref r.needle)).set 2 (reg w.base)).set 3 (reg w.size)
  refine Produces.start g.body (s := s) (n := 9) ?_ rfl
  refine At.bin (g.body.site 0) (add w.base w.size) rfl ?_
  refine At.set (g.body.site 1) w.base.toUInt64 rfl ?_
  exact At.rebase (loop g r w 0 (by omega) (by omega)) rfl

end ViveProofs.Libraries.Authored.DequeKeys.Scan
