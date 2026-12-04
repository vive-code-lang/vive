-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Body
import ViveProofs.Inference.Bodies.Records.Table

/-! Each procedure contributes exactly its lexical
    record constraints to the shared inference problem. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

open Blocks (Tracks)
open Group (bindAll labels formals initial_scope)

private def check (w : Work) (sig : Signature) := bindAll sig.params.toList >>= fun _ => w.checkBody

private def Lexical (cfg : Blocks.Config) (names : List String) (xs : Array Stmt) : Rule (World × List Ty) Unit :=
  fun g _ ds => ∃ v, Group.Parameters g.1 names g.2 v ∧ ∃ out, block cfg xs.toList v (true,out) ds

private theorem body_checked {w : Work} {sig : Signature} (ctx : Entry env allowed q)
    (header : Group.Header q w sig ty) (body : w.function.body = .statements xs) (shape : Forms allowed env xs) :
    Defines (unchanged Unit) q (slots q sig.params.toList) (Lexical (Blocks.config q) (labels sig.params.toList) xs)
      (check w sig q) .block := by
  have bounded := header.bound ctx.context.basic
  have bound := formals sig.params.toList ctx.context.basic bounded
  have all := followed (rules := fun _ => Finishes (Blocks.config q) xs.toList)
    (next := fun _ => w.checkBody) (bounded.captures ctx.context.basic)
    (ctx.context.uniform.slots header.lookup) (placed _) bound (by
      intro _ z _ st h
      rw [←Blocks.stable st.same]
      exact function body shape (ctx.after st h))
  exact all.forget.congr (by
    simp [Blocks.forget,Blocks.sequence,Rule.then,Group.placed,Finishes,Lexical,and_assoc,exists_and_left]
    intro σ ds
    constructor
    · rintro ⟨out,v,typed,pass⟩; exact ⟨v,typed,out,pass⟩
    · rintro ⟨v,typed,out,pass⟩; exact ⟨out,v,typed,pass⟩)

theorem generate (init : Incoming env allowed q) (header : Group.Header q w sig ty)
    (body : w.function.body = .statements xs) (shape : Forms allowed env xs) :
    Defines (ignored Inferred) q (world q) (law q.env q.binder? w) (w.generate sig ty q) .group := by
  rw [Group.generate_eq,←bind_assoc]
  let z := w.start ty q
  have next : Change q z [] .group := Group.start init.ready.inputs.ready
  have enter := init.enters (w := w) (header.ordinary init.ready.inputs.ready)
  have bound := (header.after next).bound enter.context.basic
  have first := body_checked enter (header.after next) body shape
  have result := Group.emitted (bound.captures enter.context.basic) first w
  have h := result.group.enter next (fun _ h => h)
  refine h.congr_model ?_
  intro σ model value demands
  have sig_ : (world q σ).procedures w.decl.name.text = some (contract σ sig) := by simp [world,header.lookup]
  have ret := header.result init.ready.inputs.ready model
  simp [Lexical,slots,z,header.names,initial_scope,law,Authored,sig_,contract,body,ret]
  rfl

theorem procedure (ctx : Incoming env allowed q) (form : Supported env allowed q w) :
    Defines (ignored Inferred) q (world q) (law q.env q.binder? w) (infer w q) .group := by
  obtain ⟨⟨f,t,header⟩,xs,src,shape⟩ := form
  obtain ⟨z,both,preserve,run⟩ := Group.enter_generate ctx.ready header
  have made := generate (ctx.after both) (header.after both) src shape
  rw [run]
  exact (made.enter both preserve).congr fun _ _ _ => by simp [law,same_authored both.same]

end ViveProofs.Inference.Bodies.Records
