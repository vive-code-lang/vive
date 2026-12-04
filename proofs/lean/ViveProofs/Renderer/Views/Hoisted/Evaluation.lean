-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Hoisted.Decision

/-! Evaluating an access with the actual flag in the caller's
    storage agrees with evaluating its selected projection. The
    packed branch reads the flag outside the offset and value locals. -/
namespace ViveProofs.Renderer.Views.Hoisted
open Vive C.Views C.Views.Hoisted
variable {vars : Vars} {s : Slots} {g : Condition}

theorem octet (h : Stored vars s g.slot on) :
    (Block.byte (some (g.decision false)) t).eval vars s heap host = (Block.byte (g.enabled false on) t).eval vars s heap host := by
  have eh : C.Views.enabled (lookup vars s) (some (g.decision false)) = C.Views.enabled (lookup vars s) (g.enabled false on) :=
    positive g h.read
  simp only [Block.eval,access,eh]

private theorem failure (h : Stored vars s g.slot on) (i : UInt64) (v : Option UInt64) :
    Packed.failure (some (g.decision true,l)) (Packed.locals (lookup vars s) i v) =
      Packed.failure ((g.enabled true on).map (·,l)) (Packed.locals (lookup vars s) i v) := by
  have cond_ : test (Packed.locals (lookup vars s) i v) (flag g.slot) = some on := by
    simpa only [test,flag,C.Scalar.Expr.eval,Packed.locals] using h.read
  rw [Packed.failure,negative g cond_]
  cases g.enabled true on <;> rfl

theorem field (h : Stored vars s g.slot on) (refusal : t.refusal = some (g.decision true,l)) :
    (Block.packed t).eval vars s heap host = (Block.packed (g.packed on l t)).eval vars s heap host := by
  let next := g.packed on l t
  have eq (i : UInt64) (v : Option UInt64) :
      Packed.failure t.refusal (Packed.locals (lookup vars s) i v) = Packed.failure next.refusal (Packed.locals (lookup vars s) i v) :=
    refusal ▸ failure h i v
  suffices packed host vars s heap t = packed host vars s heap next by simp [Block.eval,this,next]
  have ix : next.index = t.index := rfl
  have arg : next.arg = t.arg := rfl
  have apply_ : next.apply = t.apply := rfl
  simp only [packed,ix,arg,apply_,eq]

end ViveProofs.Renderer.Views.Hoisted
