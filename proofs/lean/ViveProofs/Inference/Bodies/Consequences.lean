-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Principal

/-! A nested occurrence can determine a private parameter. Passing
    another call connects that formal to the returned contract of
    the callee, regardless of allocation or occurrence order. -/
namespace ViveProofs.Inference.Bodies
open Vive.Surface Vive.Surface.Elaboration Unification

inductive Occurs (child : Expr) : Expr → Prop
  | self : Occurs child child
  | unary (arg : Occurs child a) : Occurs child (.unary op a)
  | left (arg : Occurs child a) : Occurs child (.binary op a b)
  | right (arg : Occurs child b) : Occurs child (.binary op a b)
  | argument (member : a ∈ args) (arg : Occurs child a) : Occurs child (.call fn args)

theorem Args.position {i : Nat} (args : Args p w xs ts ds) (pos : xs[i]? = some a) :
    ∃ t, ts[i]? = some t ∧ ∃ needs, Typed p w a t needs := by
  induction xs generalizing ts ds i with
  | nil => simp at pos
  | cons x xs ih =>
    cases args with
    | cons first rest =>
      cases i with
      | zero => cases pos; exact ⟨_,rfl,_,first⟩
      | succ i => simp only [List.getElem?_cons_succ] at pos ⊢; exact ih rest pos

theorem Typed.argument (ok : Typed path w (.call fn args) ret ds) (pos : args[k]? = some a) :
    ∃ t, parameter fn.text k w = some t ∧ ∃ needs, Typed path w a t needs := by
  cases ok with
  | procedure found args =>
    obtain ⟨t,hit,typed⟩ := args.position (by simpa using pos)
    exact ⟨t,by simpa [parameter,found] using hit,typed⟩

theorem Typed.result (ok : Typed path w (.call fn args) ret ds) : result fn.text w = some ret := by
  cases ok with | procedure found _ => simp [Bodies.result,found]

theorem Occurs.typed (mem : Occurs a e) (h : Typed path w e t ds) : ∃ u us, Typed path w a u us := by
  induction mem generalizing t ds with
  | self => exact ⟨_,_,h⟩
  | unary _ ih => cases h with | unary _ arg _ => exact ih arg
  | left _ ih => cases h with | binary _ arg _ _ | predicate _ arg _ _ => exact ih arg
  | right _ ih => cases h with | binary _ _ arg _ | predicate _ _ arg _ => exact ih arg
  | argument mem _ ih =>
    obtain ⟨k,hit⟩ := Array.mem_iff_getElem?.mp mem
    obtain ⟨_,_,_,use⟩ := h.argument hit
    exact ih use

theorem Answers.equal (h : Answers q rule z i a) (k : Answers q rule z j b)
    (same : ∀ w ret ds, Solution q rule w ret ds → a w = b w) :
    (z.store.typeOf i).1 = (z.store.typeOf j).1 := by
  apply Option.ext
  intro t
  change _ = some t ↔ _ = some t
  rw [h.known,k.known]
  exact ⟨fun a w t ds s => (same w t ds s).symm.trans (a w t ds s),fun b w t ds s => (same w t ds s).trans (b w t ds s)⟩

variable {q z : Problem} {f g : Signature} {i : Nat} {slot : Formal} {fn nested : Token}

theorem forced_input (profile : Term (Callable q) e) (ready : Ready q) (alloc : Allocated q)
    (ok : expression e none q = .ok v z) (head : q.signatures[fn.text]? = some f) (param : f.params[i]? = some slot)
    (site : Occurs (.call fn args) e) (arg : args[i]? = some a)
    (fixed : ∀ w t ds, Solution q (typing a q.path) w t ds → t = ty) :
    (z.store.typeOf slot.2.1).1 = some ty := by
  have fact := (parameters profile ready alloc ok).parameters _ _ _ _ head param
  apply (fact.known _).mpr
  rintro w t ds ⟨src,typed⟩
  obtain ⟨_,_,call⟩ := site.typed typed
  obtain ⟨_,hit,_,part⟩ := call.argument arg
  rw [hit,fixed _ _ _ ⟨src,part⟩]

theorem boolean_input (profile : Term (Callable q) e) (ready : Ready q) (alloc : Allocated q)
    (ok : expression e none q = .ok v z) (head : q.signatures[fn.text]? = some f) (param : f.params[i]? = some slot)
    (site : Occurs (.call fn args) e) (arg : args[i]? = some (.boolean s value)) :
    (z.store.typeOf slot.2.1).1 = some boolTy :=
  forced_input profile ready alloc ok head param site arg (fun _ _ _ h => (boolean.mp h.2).1)

/-- An incoming actual carries its determined nominal identity
    to the corresponding formal, even inside other applications. -/
theorem named_input {name : Token} (profile : Term (Callable q) e) (ready : Ready q) (alloc : Allocated q)
    (ok : expression e none q = .ok v z) (head : q.signatures[fn.text]? = some f) (param : f.params[i]? = some slot)
    (site : Occurs (.call fn args) e) (arg : args[i]? = some (.name name))
    (local_ : q.locals[name.text]? = some l) (known : (q.store.typeOf l.var).1 = some ty) :
    (z.store.typeOf slot.2.1).1 = some ty := by
  apply forced_input profile ready alloc ok head param site arg
  rintro w t ds ⟨⟨σ,model,rfl⟩,typed⟩
  have observed := (name_iff.mp typed).1
  have value := ((represents_model ready.valid).typeOf l.var ty).mp known σ model
  change named q σ name.text = some t at observed
  cases obs : l.observation <;> simp [named,local_,obs] at observed
  exact observed.symm.trans value

theorem nested_input (profile : Term (Callable q) e) (ready : Ready q) (alloc : Allocated q)
    (ok : expression e none q = .ok v z) (head : q.signatures[fn.text]? = some f) (param : f.params[i]? = some slot)
    (site : Occurs (.call fn args) e) (arg : args[i]? = some (.call nested inner))
    (callee : q.signatures[nested.text]? = some g) :
    (z.store.typeOf slot.2.1).1 = (z.store.typeOf g.result).1 := by
  have all := parameters profile ready alloc ok
  apply (all.parameters _ _ _ _ head param).equal (all.results _ _ callee)
  intro w t ds sol
  obtain ⟨_,_,call⟩ := site.typed sol.2
  obtain ⟨_,hit,_,part⟩ := call.argument arg
  exact hit.trans part.result.symm

end ViveProofs.Inference.Bodies
