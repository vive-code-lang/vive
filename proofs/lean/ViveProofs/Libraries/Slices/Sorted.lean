-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys
import ViveProofs.Libraries.IndexedSort.Workers.Direction

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace OrderTest

def code (compare : String) : List Instr :=
  [.step (.len 5 0) 1 1,
   .step (.set 6 (.lit 1)) 2 2,
   .step (.cmp .lt (.reg 6) (.reg 5)) 3 13,
   .step (.bin .sub 7 (.reg 6) (.lit 1)) 4 4,
   .step (.borrowCell 2 0 (.reg 7)) 5 18,
   .step (.borrowCell 3 0 (.reg 6)) 6 17,
   .step (.set 4 (.lit 1)) 7 7,
   .step (.call compare [] [2, 3, 4] []) 8 8,
   .step (.drop 2) 9 9,
   .step (.drop 3) 10 10,
   .step (.cmp .eq (.reg 4) (.lit 2)) 15 11,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 12 12,
   .jump 2,
   .step (.set 1 (.lit 1)) 14 14,
   .ret true,
   .step (.set 1 (.lit 0)) 16 16,
   .ret true,
   .step (.drop 2) 18 18,
   .ret false]

abbrev Worker := Keyed .order code 6
def inspect := Keyed.inspect .order code 6 7

def args (v : View) (out : Option Value) := #[v.slot,out]

private def state (v : View) (i : Nat) (s : Bank) :=
  ((((s.set 0 v.slot).set 1 none).set 5 (reg v.n)).set 6 (reg i))

variable {v : View} (g : Worker rs p q ty) (valid : v.Valid g.key)

include valid in
private theorem loop (j : Nat) (fit : j+1 < UInt64.size) (ordered : Sorted g.key.order v.read (j+1)) (s : Bank) :
    At p pol q 8 2 m (state v (j+1) s) (decision (args v) m (Sorted g.key.order v.read v.n)) := by
  let b := g.body
  refine At.lt (b.site 2) fit v.sized rfl rfl ?_ ?_
  · intro inside
    have earlier : j < v.n := by omega
    refine At.compute (b.site 3) 7 (dec j) rfl ?_
    refine fetch (b.site 4) earlier rfl rfl ?_
    refine fetch (b.site 5) inside rfl rfl ?_
    refine At.write (b.site 6) 4 1 rfl ?_
    refine g.invoke (b.site 7) (valid _ earlier) (valid _ inside) rfl (fun _ => rfl) ?_
    intro r rank
    refine Resident.dropRef (b.site 8) (v.read j) rfl ?_
    refine Resident.dropRef (b.site 9) (v.read (j+1)) rfl ?_
    refine At.eq (b.site 10) r rfl ?_ ?_
    · intro gt
      have no : ¬ Sorted g.key.order v.read v.n := fun all => rank.left.mpr (all j (j+1) (by omega) inside) gt
      refine At.write (b.site 15) 1 0 rfl ?_
      exact At.finish (b.site 16) (args v (word 0)) rfl ⟨false,rfl,rfl,rfl,by simp [no]⟩
    · intro le
      have next : (j+1)+1 < UInt64.size := Nat.lt_of_le_of_lt inside v.sized
      refine At.compute (b.site 11) 6 (inc (j+1)) rfl (At.jump (b.site 12) ?_)
      exact At.rebase (loop (j+1) next (ordered.step (rank.left.mp le))) rfl
  · intro stop
    have all : Sorted g.key.order v.read v.n := fun i k le end_ => ordered i k le (by omega)
    refine At.write (b.site 13) 1 1 rfl ?_
    exact At.finish (b.site 14) (args v (word 1)) rfl ⟨true,rfl,rfl,rfl,by simp [all]⟩
termination_by v.n-j

include valid in
theorem run : Decides p pol q m (args v) (Sorted g.key.order v.read v.n) := by
  apply decideResult
  refine Produces.start g.body (s := Bank.empty.set 0 v.slot) (n := 8) ?_ rfl
  refine length (g.body.site 0) (v := v) rfl ?_
  refine At.write (g.body.site 1) 6 1 rfl ?_
  exact At.rebase (loop g valid 0 (by decide) .singleton) rfl

end OrderTest

end ViveProofs.Libraries.Slices
