-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Facts

/-! Writing a canonical word in an allocated private cell preserves
    the entire allocation and projects to the original outer store. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {a : Address} {s : Store}

theorem allocate (ok : Space keys a s) (v : UInt64) :
    Space keys a (put s i (cell v)) := by
  intro p h
  by_cases eq : i = a p
  · exact ⟨some v.toNat,by simp [put,eq,cell]⟩
  · simpa only [Reserved,put,if_neg eq] using ok p h

theorem wrote (hit : s (a p) = some ⟨.u64,old,true⟩) (v : UInt64) :
    (State.enter [] s).write a (.outer p) v.toNat = some (State.enter [] (put s (a p) (cell v))) := by
  simp [State.write,State.lookup,State.enter,hit,guard,bind,Option.bind,Workers.word_cast,cell]

def Hidden (v : Scoped.View) (keys : List Place) := ∀ p ∈ keys, v.visible (v.inner p) = false

end ViveProofs.Renderer.Motion
