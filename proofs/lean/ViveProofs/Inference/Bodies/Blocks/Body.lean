-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Sequence
import Vive.Surface.Elaboration

/-! An ordinary function must transfer control at the end of
    its body. The source rule excludes a fall-through path. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

def Finishes (c : Config) (xs : List Stmt) : Rule World (Unit × World) :=
  fun w out ds => Block c w xs true out.2 ds

private def requireReturn (w : Work) (exit : Bool) : Solve Unit := do
  unless exit do atSite w.decl.name.toSite "S_RETURN" "function can finish without returning a value"

private theorem check_eq {w : Work} (has : w.function.body = .statements xs) :
    w.checkBody = (statements xs true >>= requireReturn w) := by
  unfold Work.checkBody requireReturn
  rw [has]

private def stop (done : Bool) : Rule World (Unit × World) :=
  Rule.guarded (fun _ => done = true) (Rule.value ((),·))

private theorem checked (ctx : Context allowed q) (exit : Bool) :
    Tracks q (world q) (stop exit) (requireReturn w exit) := by
  cases exit
  · exact failed rfl (by simp [stop,Rule.guarded])
  · exact (Tracks.pure ctx ()).congr (by simp [stop,Rule.guarded])

theorem function {w : Work} (form : w.function.body = .statements xs)
    (forms : Forms allowed q.env xs) (ctx : Entry allowed q) :
    Tracks q (world q) (Finishes (config q) xs.toList) w.checkBody := by
  rw [check_eq form]
  have h := Tracks.sequence (next := requireReturn w) (rules := stop) ctx.context.captures
    (generates (top := true) forms ctx) (fun d _ _ st => checked (ctx.after st).context d)
  exact h.congr (by
    intro σ out ds
    obtain ⟨⟨⟩,r⟩ := out
    simp [sequence,Rule.then,block,stop,Rule.guarded,Rule.value,Finishes,and_assoc])

theorem function_iff {w : Work} (form : w.function.body = .statements xs)
    (forms : Forms allowed q.env xs) (ctx : Entry allowed q) (init : FreshBody q) :
    Returns (closeResult w.checkBody q) () ↔
      PrincipalType (Alternatives q (world q)) (forget (Finishes (config q) xs.toList)) q.env () :=
  (function form forms ctx).forget.close_result init

end ViveProofs.Inference.Bodies.Blocks
