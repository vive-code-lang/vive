-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Reader

def code (step : String) : List Instr :=
  [.step (.unpack 1 [4, 5]) 1 1,
   .step (.call step [] [0, 4, 2] []) 2 6,
   .step (.set 3 (.reg 5)) 3 3,
   .step (.bin .sub 5 (.reg 5) (.lit 1)) 4 4,
   .step (.pack 1 [4, 5]) 5 5,
   .ret true,
   .step (.pack 1 [4, 5]) 7 7,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) (b : Bool) :=
  Delegate p q code 3 (fun inner => Range.Reader.Layout p inner b)

def inspect (p : Checked) (q : CheckedProc) (b : Bool) : Option (Layout p q b) :=
  delegate p q 1 code 3 (fun inner => Range.Reader.inspect p inner b)

theorem worker (g : Layout p q b) (ok : Ready v x s) :
    ∃ cost out, Returns p pol cost (Machine.frame q (Iter.args v x s none)) m (useful x)
      (Iter.args v (x.next b) out (pair v x b)) m ∧ Ready v (x.next b) out ∧ Shift.Update s out x b := by
  obtain ⟨_,out,run_,rest⟩ := Range.Reader.worker (m:=m) (pol:=pol) g.inner ok
  let y := x.next b
  let u := Range.image v y out
  let val := pair v x b
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (Iter.args v x s none)) m (useful x) (Iter.args v y out val) m := by
    let init := (Bank.empty.set 0 (ref v.object)).set 1 (some (Iter.image v x s))
    apply Produces.returns
    refine Produces.start g.body (n:=6) (s:=init) ?_ rfl
    refine Records.unpack (g.body.site 0) [Range.image v x s,.word x.length.toUInt64] rfl ?_
    refine At.call g.target (g.body.site 1) (fun t => (t.set 4 (some u)).set 2 val) run_ rfl
      (restore_pair rfl) ?_
    by_cases live : x.live
    · simp only [useful,live,decide_true,↓reduceIte]
      have pos : 1 ≤ x.length := by unfold Interval.live Interval.length at *; omega
      have minus : x.length.toUInt64-1 = y.length.toUInt64 := by rw [Interval.length_next]; exact Library.word_sub pos
      refine At.set (g.body.site 2) x.length.toUInt64 rfl ?_
      refine At.bin (g.body.site 3) minus rfl ?_
      refine Records.pack (g.body.site 4) [u,.word y.length.toUInt64] rfl ?_
      exact At.finish (g.body.site 5) (Iter.args v y out val) rfl ⟨rfl,rfl,rfl⟩
    · simp only [useful,live,decide_false,Bool.false_eq_true,↓reduceIte]
      have eq : y = x := by simp [y,Interval.next,live]
      refine Records.pack (g.body.site 6) [u,.word x.length.toUInt64] rfl ?_
      refine At.finish (g.body.site 7) (Iter.args v y out val) ?_ ⟨rfl,rfl,rfl⟩
      rw [eq];simp only [u,eq];rfl
  obtain ⟨cost,ran⟩ := proof
  exact ⟨cost,out,ran,rest⟩

end Reader

end Iter

end Shared

end ViveProofs.Libraries.BTree
