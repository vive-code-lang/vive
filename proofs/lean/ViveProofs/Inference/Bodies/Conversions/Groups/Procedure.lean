-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Language

/-! The generated body in a procedure row contributes
    exactly the restrictions and suggestions of its
    independent lexical judgment. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

open Group (labels bindAll Bounded Header)

private def check (w : Work) (sig : Signature) := bindAll sig.params.toList >>= fun _ => w.checkBody

private def Lexical (dest : Targets) (cfg : Blocks.Config) (names : List String) (xs : Array Stmt) : Policy (World × List Ty) Unit :=
  fun g v ds => ∃ locals, Group.Parameters g.1 names g.2 locals ∧ ∃ out, Scripts.Block dest cfg locals xs.toList true out v.2 ds

private theorem checked {w : Work} {sig : Signature} (ctx : Scripts.Entry lang q) (bounded : Bounded q sig.params.toList)
    (body : w.function.body = .statements xs) (shape : Blocks.Forms lang.allowed q.env xs) :
    Describes (unchanged Unit) q (slots q sig.params.toList) (Lexical lang.target (Blocks.config q) (labels sig.params.toList) xs)
      (check w sig q) .block := by
  have bound := Group.formals sig.params.toList ctx.context.base bounded
  have all := Scripts.beginWith (rules := fun _ => Scripts.Finishes lang.target (Blocks.config q) xs.toList)
    (next := fun _ => w.checkBody) (bounded.captures ctx.context.base) bound (by
      intro _ z _ step
      rw [←Scripts.stable step]
      exact Scripts.body body (step.env.symm ▸ shape) (ctx.after step))
  apply all.forget.congr
  simp [Scripts.forget,Scripts.continueWith,proceed,Group.placed,Scripts.Finishes,Lexical,and_assoc,exists_and_left]
  intro σ hs ds
  constructor
  · rintro ⟨out,v,typed,pass⟩; exact ⟨v,typed,out,pass⟩
  · rintro ⟨v,typed,out,pass⟩; exact ⟨out,v,typed,pass⟩

private theorem emitted {pass : Solve Unit} (capture : Captures q.store.size ctx)
    (first : Describes (unchanged Unit) q ctx rule (pass q) .block) (w : Work) :
    Describes (ignored Inferred) q ctx rule ((pass >>= fun _ => w.snapshot <$> get) q) .block := by
  have all := Describes.follow (next := fun _ => w.snapshot <$> get) (right := ignored Inferred)
    (after := Rule.value fun _ => ()) capture first (by
      intro _ z _ _ h
      exact defines_value (Blocks.quiet h.move.ready rfl rfl rfl) (fun _ x => x) trivial (fun _ => rfl))
  exact all.congr (by
    intro σ ⟨⟨⟩,hs⟩ ds
    constructor
    · rintro ⟨⟨⟩,_,_,r,⟨_,rfl⟩,rfl⟩;simpa using r
    · intro r;exact ⟨(),ds,[],r,⟨rfl,rfl⟩,by simp⟩)

theorem generate (ready : Entry lang q) (header : Header q w sig ty)
    (body : w.function.body = .statements xs) (shape : Blocks.Forms lang.allowed q.env xs) :
    Describes (ignored Inferred) q (world q) (ruleOf (effective lang.target q) w) (w.generate sig ty q) .group := by
  rw [Group.generate_eq,←bind_assoc]
  let z := w.start ty q
  have next : Change q z [] .group := Group.start ready.inputs.ready
  have init := ready.start (w := w) (header.ordinary ready.inputs.ready)
  have bound := (header.after next).bound init.context.base
  have body_ := checked init bound body shape
  have result := emitted (bound.captures init.context.base) body_ w
  have h := result.group.enter next (fun _ h => h)
  apply h.congr_model
  intro σ model v ds
  have contract_ : (world q σ).procedures w.decl.name.text = some (contract σ sig) := by
    simp [world,header.lookup]
  have ret := header.result ready.inputs.ready model
  simp [Lexical,slots,z,header.names,Group.initial_scope,ruleOf,effective,Procedure,contract_,contract,body,ret]
  rfl

theorem procedure (ctx : Entry lang q) (form : Group.Supported lang.allowed q w) :
    Describes (ignored Inferred) q (world q) (ruleOf (effective lang.target q) w) (infer w q) .group := by
  obtain ⟨⟨f,t,header⟩,xs,src,shape⟩ := form
  obtain ⟨z,both,preserve,run⟩ := Group.enter_generate ctx.plain header
  have made := generate (ctx.after (erased both)) (header.after both) src (both.same.env.symm ▸ shape)
  rw [run]
  exact (made.enter both preserve).congr fun _ _ _ => by simp [ruleOf,same (erased both)]

end ViveProofs.Inference.Bodies.Conversions.Groups
