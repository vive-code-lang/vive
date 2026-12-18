-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Keys
import ViveProofs.Libraries.IndexedSort.Workers.Direction

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

namespace OrderTest

def code (compare : String) : List Instr :=
  [.step (.len 2 0) 1 1,
   .step (.set 4 (.lit 1)) 2 2,
   .step (.cmp .lt (.reg 4) (.reg 2)) 3 14,
   .step (.set 3 (.reg 4)) 4 4,
   .step (.bin .sub 5 (.reg 4) (.lit 1)) 5 5,
   .step (.borrowCell 6 0 (.reg 5)) 6 16,
   .step (.borrowCell 7 0 (.reg 4)) 7 17,
   .step (.set 8 (.lit 1)) 8 8,
   .step (.call compare [] [6, 7, 8] []) 18 18,
   .step (.cmp .eq (.reg 8) (.lit 2)) 10 12,
   .step (.scalar 1 (.boolSet false)) 11 11,
   .ret true,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 13 13,
   .jump 2,
   .step (.scalar 1 (.boolSet true)) 15 15,
   .ret true,
   .ret false,
   .step (.endLoans [6]) 16 16,
   .step (.endLoans [6, 7]) 9 9]

abbrev Worker := Keyed .order code 7
def inspect := Keyed.inspect .order code 7 8

def args (v : View) (out : Option Value) := #[v.slot,out]

private def state (v : View) (i : Nat) (s : Bank) :=
  (((s.set 0 v.slot).set 1 none).set 2 (reg v.n)).set 4 (reg i)

variable {v : View} (g : Worker rs p q ty) (valid : v.Valid g.key)

include valid in
private theorem loop (j : Nat) (fit : j+1 < UInt64.size) (ordered : Sorted g.key.order v.read (j+1)) (s : Bank) :
    At p pol q 9 2 m (state v (j+1) s) (decision (args v) m (Sorted g.key.order v.read v.n)) := by
  let b := g.body
  refine At.lt (b.site 2) fit v.sized rfl rfl ?_ ?_
  · intro inside
    have earlier : j < v.n := by omega
    refine At.set (b.site 3) (j+1).toUInt64 rfl ?_
    refine At.bin (b.site 4) (dec j) rfl ?_
    refine fetch (b.site 5) earlier rfl rfl ?_
    refine fetch (b.site 6) inside rfl rfl ?_
    refine At.set (b.site 7) 1 rfl ?_
    refine g.invoke (b.site 8) (valid _ earlier) (valid _ inside) rfl (fun _ => rfl) ?_
    intro r rank
    refine At.endLoans (b.site 18) rfl ?_
    refine At.eq (b.site 9) r rfl ?_ ?_
    · intro gt
      have no : ¬ Sorted g.key.order v.read v.n := fun all => rank.left.mpr (all j (j+1) (by omega) inside) gt
      refine At.write (b.site 10) 1 0 rfl ?_
      exact At.finish (b.site 11) (args v (word 0)) rfl ⟨false,rfl,rfl,rfl,by simp [no]⟩
    · intro le
      have next : (j+1)+1 < UInt64.size := Nat.lt_of_le_of_lt inside v.sized
      refine At.bin (b.site 12) (inc (j+1)) rfl (At.jump (b.site 13) ?_)
      exact At.rebase (loop (j+1) next (ordered.step (rank.left.mp le))) rfl
  · intro stop
    have all : Sorted g.key.order v.read v.n := fun i k le end_ => ordered i k le (by omega)
    refine At.write (b.site 14) 1 1 rfl ?_
    exact At.finish (b.site 15) (args v (word 1)) rfl ⟨true,rfl,rfl,rfl,by simp [all]⟩
termination_by v.n-j

include valid in
theorem run : Decides p pol q m (args v) (Sorted g.key.order v.read v.n) := by
  apply decideResult
  refine Produces.start g.body (s := Bank.empty.set 0 v.slot) (n := 9) ?_ rfl
  refine length (g.body.site 0) (v := v) rfl ?_
  refine At.set (g.body.site 1) 1 rfl ?_
  exact At.rebase (loop g valid 0 (by decide) .singleton) rfl

end OrderTest

end ViveProofs.Libraries.Slices
