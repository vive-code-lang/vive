-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.State

/-! Entering a lexical or iteration frame and returning
    from it preserves the accumulated site annotations.
    Both scopes retain the shared procedure contracts. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open Blocks (Layer)
open ViveProofs.Parser (reads_bind)

private theorem push (l : Layer) (q) : Quiet q (l.push q) := by cases l <;> exact Quiet.fixed rfl rfl rfl rfl
private theorem pop (l : Layer) (q z) : Quiet z (l.pop q z) := by cases l <;> exact Quiet.fixed rfl rfl rfl rfl

theorem region (l : Layer) (ctx : Conversions.Scripts.Entry plan q)
    (content : ∀ {x z}, Parser.Reads action (l.push q) x z → Journey plan (l.push q) z why)
    (ok : Parser.Reads (l.region action) q out z) : Journey plan q z why := by
  change Parser.Reads (action >>= fun x => (modify (l.pop q) >>= fun _ => pure x)) (l.push q) out z at ok
  obtain ⟨_,u,read,last⟩ := (reads_bind ..).mp ok
  have j := content read
  have eq : l.pop q u = z := (EStateM.Result.ok.inj last).2
  subst z
  obtain ⟨cs,move⟩ := j.motion
  have a := l.push_state ctx.context.ready
  exact j.wrap a (push l q) (Conversions.Scripts.pop_state l ctx.context.ready ((Conversions.erased a).then move)) (pop l q u)

theorem Block.nested (go : Block plan env xs) (ctx : Conversions.Scripts.Entry plan q) (e : q.env = env)
    (ok : Parser.Reads (Elaboration.nested (statements xs top)) q out z) : Journey plan q z (cmds xs.toList) := by
  rw [←Layer.region_nested] at ok
  exact region .lexical ctx (fun read => go (ctx.push .lexical) e read) ok

end ViveProofs.Inference.Bodies.Occurrences.Statements
