-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.State

/-! Introducing a name checks the current lexical scope. A
    successful binding shadows an outer name and shares the
    inferred type of the right-hand side. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

def install (w : World) (n : String) (ty : Ty) (idx := false) : World :=
  {w with
    locals := fun k => if n == k then some ty else w.locals k
    introduced := fun k => n == k || w.introduced k
    indices := fun k => if n == k then idx else w.indices k}

def introduces (n : String) (idx : Bool) : Rule (World × Ty) (Unit × World) :=
  fun g out ds => g.1.introduced n = false ∧ out = ((),install g.1 n g.2 idx) ∧ ds = []

private def put (q : Problem) (t : Token) (v : Var) (idx param : Bool) :=
  {q with
    locals := q.locals.insert t.text ⟨t,v,idx,param,false⟩
    scope := q.scope.insert t.text
    bindings := q.bindings.insert t.toSite.key v
    origins := q.origins.insert t.toSite.key t}

private theorem available (ready : Ready q) (lt : v < q.store.size) : Ready (put q t v idx param) := by
  refine ⟨ready.valid,ready.boolean,ready.anchors,?_⟩
  intro n l eq
  simp only [put,Std.TreeMap.getElem?_insert] at eq
  split at eq
  · cases Option.some.inj eq; exact lt
  · exact ready.bindings _ _ eq

private theorem installed (q t v idx param σ) : world (put q t v idx param) σ = install (world q σ) t.text (σ v) idx := by
  unfold world install
  congr 1 <;> funext k <;>
    simp only [named,put,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq,beq_iff_eq,
      Std.HashSet.contains_insert] <;> split <;> rfl

private theorem push {t : Token} (read : track t.toSite q = .ok () z) (ok : z.scope.contains t.text = false) :
    Elaboration.bind t v idx param q = .ok () (put z t v idx param) := by
  unfold Elaboration.bind
  simp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,read,ok,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem duplicate {t : Token} (read : track t.toSite q = .ok () z) (ok : z.scope.contains t.text = true) :
    ∃ msg, Elaboration.bind t v idx param q = .error msg z := by
  unfold Elaboration.bind
  simp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,read,ok,↓reduceIte]
  exact ⟨_,rfl⟩

theorem introduce (t : Token) (idx param : Bool) (ctx : Context allowed q) (lt : v < q.store.size) :
    Tracks q (against q v) (introduces t.text idx) (Elaboration.bind t v idx param) := by
  obtain ⟨z,read,step,store⟩ := track_stable ctx.ready t.toSite
  cases h : z.scope.contains t.text with
  | false =>
    let out := put z t v idx param
    have end_ : Delta z out [] := quiet (available step.ready (store.symm ▸ lt)) rfl rfl rfl
    let value := fun g : World × Ty => ((),install g.1 t.text g.2 idx)
    have hit : Tracks q (against q v) (Rule.value value) (Elaboration.bind t v idx param) :=
      Tracks.value ctx (push read h) (step.block.then end_) (fun _ m => store.symm ▸ m)
        (by intro σ; rw [installed,same_world step.same])
    exact hit.congr (by simp [Rule.value,value,against,introduces,world,←step.same.scope,h])
  | true =>
    obtain ⟨msg,err⟩ := duplicate (v := v) (idx := idx) (param := param) read h
    exact failed err (by simp [against,introduces,world,←step.same.scope,h])

end ViveProofs.Inference.Bodies.Blocks
