-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Nested

/-! The immutable count index shares the type of the
    endpoint. The loop body retains its hints upon
    leaving the index's lexical scope. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


open Blocks (Layer enterLoop countScope indexBody install repeatIndex)

private def placed (dest : Targets) (cfg : Config) (n : Token) (xs : Array Stmt) : Policy (World × Ty) (Bool × World) :=
  fun g out ds => g.1.introduced n.text = false ∧ block dest cfg xs.toList (install g.1 n.text g.2 true) out ds

private theorem bodyWithIndex (ctx : Entry lang q) (lt : v < q.store.size) (sub : Checked lang q.env xs) :
    Tracks q (against q v) (placed lang.target (config q) n xs) (indexBody n xs v) := by
  have first := Blocks.introduce n true false ctx.context.base lt
  have h := beginWith (next := fun _ => statements xs) (rules := fun _ => block lang.target (config q) xs.toList)
    (ctx.context.capturesType lt) first (by
      intro _ z _ step_
      rw [←stable step_]
      exact sub z (ctx.after step_) step_.env)
  exact h.congr (by simp [continueWith,proceed,Blocks.introduces,placed,against,and_assoc])

private def wrappedBody (dest : Targets) (cfg : Config) (n : Token) (xs : Array Stmt) : Policy (World × Ty) (Bool × World) :=
  fun g out ds => (∃ z, Block dest cfg (countScope g.1 n.text g.2) xs.toList out.1.1 z out.2 ds) ∧ out.1.2 = g.1

private theorem wrap (cfg : Config) (n : Token) (xs : Array Stmt) :
    carrying .iteration (carrying .lexical (placed dest cfg n xs)) = wrappedBody dest cfg n xs := by
  funext ⟨w,ty⟩ ⟨out,opts⟩ ds
  have depth (z) (h : Block dest cfg (countScope w n.text ty) xs.toList out.1 z opts ds) : z.depth = w.depth+1 := h.depth
  apply propext
  change (∃ v, (∃ z, (false = false ∧ Block dest cfg (countScope w n.text ty) _ out.1 z opts ds) ∧
      v = Layer.leave .lexical (enterLoop w) z) ∧ out.2 = Layer.leave .iteration w v) ↔ _
  constructor
  · rintro ⟨_,⟨z,⟨_,h⟩,rfl⟩,eq⟩
    exact ⟨⟨z,h⟩,by simpa [Layer.leave,enterLoop,depth z h] using eq⟩
  · rintro ⟨⟨z,h⟩,eq⟩
    exact ⟨_,⟨z,⟨rfl,h⟩,rfl⟩,by simpa [Layer.leave,enterLoop,depth z h] using eq⟩

def counted (dest : Targets) (cfg : Config) (n : Token) (xs : Array Stmt) : Policy (World × Ty) (Bool × World) :=
  fun g out ds => (∃ b z, Block dest cfg (countScope g.1 n.text g.2) xs.toList b z out.2 ds) ∧ out.1 = (false,g.1)

theorem count_body (ctx : Entry lang q) (lt : v < q.store.size) (sub : Checked lang q.env xs) :
    Tracks q (against q v) (counted lang.target (config q) n xs) (repeatIndex n xs v) := by
  have enter := ctx.push .iteration
  have body := bodyWithIndex (n := n) (enter.push .lexical) lt sub
  have a := carries .lexical enter.context lt body
  have two := carries .iteration ctx.context lt a
  rw [wrap] at two
  have h := Tracks.thenFixed (next := fun _ => pure false) (f := fun _ v => (false,v)) (ctx.context.capturesType lt) two
    (fun _ _ _ step_ => Blocks.Tracks.pure (ctx.context.after step_).base false)
  exact h.congr (by
    intro σ out ds
    constructor
    · rintro ⟨b,v,⟨⟨z,h⟩,rfl⟩,eq⟩
      exact ⟨⟨b,z,h⟩,eq⟩
    · rintro ⟨⟨b,z,h⟩,eq⟩
      exact ⟨b,world q σ,⟨⟨z,h⟩,rfl⟩,eq⟩)

end ViveProofs.Inference.Bodies.Conversions.Scripts
