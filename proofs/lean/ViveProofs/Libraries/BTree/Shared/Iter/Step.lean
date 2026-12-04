-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Step

def code (step : String) : List Instr :=
  [.step (.unpack 1 [5, 6]) 1 1,
   .step (.set 4 (.reg 2)) 2 2,
   .step (.call step [] [0, 5, 4, 3] []) 3 6,
   .step (.bin .sub 6 (.reg 6) (.lit 1)) 4 4,
   .step (.pack 1 [5, 6]) 5 5,
   .ret true,
   .step (.pack 1 [5, 6]) 7 7,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 3 (Range.Step.Layout p)

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 2 code 3 (Range.Step.inspect p)

def args (v : Arena) (x : Interval) (s : Paths) (b : Bool) (val : Option Value) :=
  #[ref v.object,some (Iter.image v x s),word (dir b),val]

theorem worker (g : Layout p q) (ok : Ready v x s) (b : Bool) :
    ∃ cost out, Returns p pol cost (Machine.frame q (args v x s b none)) m (useful x)
      (args v (x.next b) out b (pair v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  obtain ⟨_,out,run_,rest⟩ := Range.Step.worker (m:=m) (pol:=pol) g.inner ok b
  let y := x.next b
  let u := Range.image v y out
  let val := pair v x b
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (args v x s b none)) m (useful x) (args v y out b val) m := by
    let init := ((Bank.empty.set 0 (ref v.object)).set 1 (some (Iter.image v x s))).put 2 (dir b)
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=7) (s:=init) ?_ rfl
    refine Records.unpack (g.body.site 0) [Range.image v x s,.word x.length.toUInt64] rfl ?_
    refine At.write (g.body.site 1) 4 (dir b) rfl ?_
    refine At.call g.target (g.body.site 2) (fun t => (t.set 5 (some u)).set 3 val) run_ rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    by_cases live : x.live
    · simp only [useful,live,decide_true,↓reduceIte]
      have pos : 1 ≤ x.length := by unfold Interval.live Interval.length at *; omega
      have minus : x.length.toUInt64-1 = y.length.toUInt64 := by rw [Interval.length_next]; exact Library.word_sub pos
      refine At.compute (g.body.site 3) 6 minus rfl ?_
      refine Records.pack (g.body.site 4) [u,.word y.length.toUInt64] rfl ?_
      exact At.finish (g.body.site 5) (args v y out b val) rfl ⟨rfl,rfl,rfl⟩
    · simp only [useful,live,decide_false,Bool.false_eq_true,↓reduceIte]
      have eq : y = x := by simp [y,Interval.next,live]
      refine Records.pack (g.body.site 6) [u,.word x.length.toUInt64] rfl ?_
      refine At.finish (g.body.site 7) (args v y out b val) ?_ ⟨rfl,rfl,rfl⟩
      rw [eq];simp only [u,eq];rfl
  obtain ⟨cost,ran⟩ := proof
  exact ⟨cost,out,ran,rest⟩

end Step

end Iter

end Shared

end ViveProofs.Libraries.BTree
