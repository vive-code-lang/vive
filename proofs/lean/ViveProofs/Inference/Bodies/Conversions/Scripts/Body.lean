-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Sequence

/-! Success of a procedure body requires a terminal
    block. The selected typings use the enclosing
    result throughout both arms of each branch. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


open Blocks (check_eq requireReturn Forms stop)

def Finishes (dest : Targets) (c : Config) (xs : List Stmt) : Policy World (Unit × World) :=
  fun w out => Block dest c w xs true out.1.2 out.2

theorem body {w : Work} (form : w.function.body = .statements xs)
    (forms : Forms lang.allowed q.env xs) (ctx : Entry lang q) :
    Tracks q (world q) (Finishes lang.target (config q) xs.toList) w.checkBody := by
  rw [check_eq form]
  have h := Tracks.sequence (next := requireReturn w) (rules := fun b => plain (stop b)) ctx.context.captures
    (generates (top := true) forms ctx) (fun d _ _ st => Tracks.lift (Blocks.checked (ctx.after st).context.base d))
  let rule : Rule (World × (Bool × World)) (Unit × World) := fun g => stop g.2.1 g.2.2
  change Tracks _ _ (chain _ (plain rule)) _ at h
  rw [chain_plain] at h
  exact h.congr (by
    intro σ ⟨⟨⟨⟩,r⟩,hs⟩ ds
    simp [follow,rule,block,stop,Rule.guarded,Rule.value,Finishes,and_assoc])

theorem body_iff {w : Work} (form : w.function.body = .statements xs)
    (forms : Forms lang.allowed q.env xs) (ctx : Entry lang q) (init : FreshBody q) :
    Returns (closeResult w.checkBody q) () ↔
      Principal (Inference.Alternatives q (world q)) (forget (Finishes lang.target (config q) xs.toList)) q.env () :=
  (body form forms ctx).forget.close_result init

end ViveProofs.Inference.Bodies.Conversions.Scripts
