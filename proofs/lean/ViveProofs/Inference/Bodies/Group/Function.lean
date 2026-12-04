-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Group.Header

/-! A generated procedure binds its ordered input positions
    and types the body in that fresh scope. Its equations
    use the same contract as every other caller. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

open Blocks (Tracks)

private def check (w : Work) (sig : Signature) := bindAll sig.params.toList >>= fun _ => w.checkBody

private def run (w : Work) (sig : Signature) := check w sig >>= fun _ => w.snapshot <$> get

private theorem run_eq (w : Work) (sig : Signature) (ty : Ty) :
    w.generate sig ty q = run w sig (w.start ty q) := by
  have pairs : (do for (name,v,_) in sig.params do Elaboration.bind name v false true) = bindAll sig.params.toList :=
    Traversal.forIn_sequence put sig.params
  unfold Work.generate run check
  rw [←pairs]
  simp [bind_assoc]
  rfl

theorem generate_eq (w : Work) (sig : Signature) (ty : Ty) :
    w.generate sig ty q = (bindAll sig.params.toList >>= fun _ => w.checkBody >>= fun _ => w.snapshot <$> get) (w.start ty q) := by
  rw [run_eq]
  simp [run,check,bind_assoc]

private def Lexical (cfg : Blocks.Config) (names : List String) (xs : Array Stmt) : Rule (World × List Ty) Unit :=
  fun g _ ds => ∃ v, Parameters g.1 names g.2 v ∧ ∃ out, Blocks.Block cfg v xs.toList true out ds

private theorem checked {w : Work} {sig : Signature} (ctx : Blocks.Entry allowed q) (bounded : Bounded q sig.params.toList)
    (body : w.function.body = .statements xs) (shape : Blocks.Forms allowed q.env xs) :
    Defines (unchanged Unit) q (slots q sig.params.toList) (Lexical (Blocks.config q) (labels sig.params.toList) xs)
      (check w sig q) .block := by
  have bound := formals sig.params.toList ctx.context bounded
  have all := Tracks.sequence (rules := fun _ => Blocks.Finishes (Blocks.config q) xs.toList)
    (next := fun _ => w.checkBody) (bounded.captures ctx.context) bound (by
      intro _ z _ step
      rw [←Blocks.stable step.same]
      exact Blocks.function body (step.same.env.symm ▸ shape) (ctx.after step))
  exact all.forget.congr (by
    simp [Blocks.forget,Blocks.sequence,Rule.then,placed,Blocks.Finishes,Lexical,and_assoc,exists_and_left]
    intro σ ds
    constructor
    · rintro ⟨out,v,typed,pass⟩; exact ⟨v,typed,out,pass⟩
    · rintro ⟨v,typed,out,pass⟩; exact ⟨out,v,typed,pass⟩)

private theorem emitted {pass : Solve Unit} (capture : Captures q.store.size ctx)
    (first : Defines (unchanged Unit) q ctx rule (pass q) .block) (w : Work) :
    Defines (ignored Inferred) q ctx rule ((pass >>= fun _ => w.snapshot <$> get) q) .block := by
  have all := Defines.bind (next := fun _ => w.snapshot <$> get) (right := ignored Inferred)
    (after := Rule.value fun _ => ()) capture first (by
      intro _ z cs h
      exact defines_value (Blocks.quiet h.state.ready rfl rfl rfl) (fun _ x => x) trivial (fun _ => rfl))
  exact all.congr (by
    simp [Rule.then,Rule.value]
    exact fun _ _ _ => ⟨fun ⟨_,h⟩ => h,fun h => ⟨_,h⟩⟩)

theorem generate (ready : ReadyGroup allowed q) (header : Header q w sig ty)
    (body : w.function.body = .statements xs) (shape : Blocks.Forms allowed q.env xs) :
    Defines (ignored Inferred) q (world q) (RuleOf q.env q.binder? w) (w.generate sig ty q) .group := by
  rw [run_eq]
  let z := w.start ty q
  have next : Change q z [] .group := start ready.inputs.ready
  have init := ready.begin_ (w := w) (header.ordinary ready.inputs.ready)
  have bound := (header.after next).bound init.context
  have entry := checked init bound body shape
  have result := emitted (bound.captures init.context) entry w
  have h := result.group.enter next (fun _ h => h)
  refine h.congr_model ?_
  intro σ model value demands
  have contract_ : (world q σ).procedures w.decl.name.text = some (contract σ sig) := by
    simp [world,header.lookup]
  have ret := header.result ready.inputs.ready model
  simp [Lexical,slots,z,header.names,initial_scope,RuleOf,Procedure,contract_,contract,body,ret]
  rfl

private def changePath (q : Problem) (path : String) := {q with path}

private theorem changed (ctx : Ready q) (path : String) : Change q (changePath q path) [] .group :=
  ⟨⟨ctx.valid,ctx.boolean,ctx.anchors,ctx.bindings⟩,rfl,Nat.le_refl _,by simp [changePath],by simp [Scoped],fun _ h => h⟩

private theorem inference (w : Work) (slot : q.signatures[w.decl.name.text]? = some f) :
    infer w q = ((w.checkContract f) >>= (w.generate f)) (changePath q w.path) := by
  have lookup : q.signatures.get! w.decl.name.text = f := by
    simp [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_getD_default,Std.HashMap.getD_eq_getD_getElem?,slot]
  change (w.checkContract (q.signatures.get! w.decl.name.text) >>= w.generate (q.signatures.get! w.decl.name.text)) _ = _
  rw [lookup]
  rfl

theorem enter_generate (ctx : ReadyGroup allowed q) (header : Header q w f t) :
    ∃ z, Change q z [] .group ∧ (∀ σ, Model q.store σ → Model z.store σ) ∧ infer w q = w.generate f t z := by
  have step := changed ctx.inputs.ready w.path
  obtain ⟨z,run,read⟩ := entry w f (header.after step).entry
  obtain ⟨more,preserve⟩ := read step.ready
  refine ⟨z,step.then more.group,preserve,?_⟩
  rw [inference w header.lookup]
  change EStateM.bind (w.checkContract f) _ _ = _
  change w.checkContract f (changePath q w.path) = .ok t z at run
  rw [EStateM.bind,run]

theorem procedure (ctx : ReadyGroup allowed q) (form : Supported allowed q w) :
    Defines (ignored Inferred) q (world q) (RuleOf q.env q.binder? w) (infer w q) .group := by
  obtain ⟨⟨f,t,header⟩,xs,src,shape⟩ := form
  obtain ⟨z,both,preserve,run⟩ := enter_generate ctx header
  have made := generate (ctx.after both) (header.after both) src (both.same.env.symm ▸ shape)
  rw [run]
  have result := made.enter both preserve
  exact result.congr fun _ _ _ => by simp [RuleOf,same_procedure both.same]

end ViveProofs.Inference.Bodies.Group
