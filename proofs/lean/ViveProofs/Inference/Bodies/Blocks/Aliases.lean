-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Principal
import ViveProofs.Inference.Bodies.Consequences

/-! A return annotation can determine a binding many statements
    earlier. A lexical path follows a copied name or passes an
    unrelated declaration that preserves the current name. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

inductive Aliases : String → List Stmt → String → Prop
  | same : Aliases n [] n
  | copy (tail : Aliases target.text xs n) :
      Aliases src.text (.bind target ann (.name src) :: xs) n
  | pass (fresh : target.text ≠ name) (tail : Aliases name xs n) :
      Aliases name (.bind target ann e :: xs) n

private theorem next {s : Stmt} {w : World}
    (h : Block c w (s :: xs ++ [last]) stop out ds) :
    ∃ v needs tail, Step c w s false v needs ∧ Block c v (xs ++ [last]) stop out tail := by
  change block c (s :: (xs ++ [last])) w (stop,out) ds at h
  rw [cons] at h
  obtain ⟨⟨b,v⟩,uses,tail,one,more,_⟩ := h
  cases b
  · exact ⟨v,uses,tail,one,more⟩
  · simp [resume,Rule.guarded] at more

theorem last {before : List Stmt} (h : Block c w (before ++ [.ret site (some e)]) done z ds) :
    ∃ uses, Typed c.path z e c.result uses := by
  induction before generalizing w ds with
  | nil =>
    cases h with
    | done exit => cases exit; exact ⟨_,by assumption⟩
    | next exit _ => cases exit
  | cons a xs ih =>
    obtain ⟨_,_,_,_,tail⟩ := next h
    exact ih tail

theorem Aliases.identified {name : Token} (path : Aliases n xs name.text)
    (h : Block c w (xs ++ [.ret site (some (.name name))]) done z ds) :
    w.locals n = some c.result := by
  generalize eq : name.text = k at path
  induction path generalizing w ds with
  | same =>
    cases h with
    | done exit =>
      cases exit with
      | ret value => rw [←eq]; exact (name_iff.mp value).1
    | next exit _ => cases exit
  | copy tail ih =>
    obtain ⟨_,_,_,one,more⟩ := next h
    cases one with
    | binding value _ _ =>
      have answer := ih more eq
      simp [install] at answer
      exact (name_iff.mp value).1.trans (congrArg some answer)
  | pass fresh tail ih =>
    obtain ⟨_,_,_,one,more⟩ := next h
    cases one with
    | binding _ _ _ =>
      simpa [install,fresh] using ih more eq

private theorem answer {source output : Problem} (valid : Valid output.store) {key : String}
    (all : ∀ σ, Model output.store σ → named source σ key = some t) :
    ∃ l, source.locals[key]? = some l ∧ l.observation = false ∧ (output.store.typeOf l.var).1 = some t := by
  have repr := represents_model valid
  obtain ⟨σ,h⟩ := repr.satisfiable
  have present := all σ h
  cases slot : source.locals[key]? <;> simp [named,slot] at present
  rename_i l
  cases obs : l.observation <;> simp [obs] at present
  exact ⟨l,rfl,obs,(repr.typeOf l.var t).mpr (fun σ h => by simpa [named,slot,obs] using all σ h)⟩

variable {name : Token} {xs : Array Stmt} {before : List Stmt}

theorem final_name (forms : Forms allowed q.env xs) (ctx : Entry allowed q)
    (run : statements xs top q = .ok exit z) (ret : xs.toList = before ++ [.ret site (some (.name name))]) :
    ∃ l, z.locals[name.text]? = some l ∧ l.observation = false ∧ (z.store.typeOf l.var).1 = some q.result := by
  obtain ⟨cs,gen⟩ := (generates forms ctx).generated run
  apply answer gen.state.ready.valid
  intro σ model
  have h := gen.sound σ model
  rw [ret] at h
  obtain ⟨_,type⟩ := last h
  exact (name_iff.mp type).1

theorem returned_alias (forms : Forms allowed q.env xs) (ctx : Entry allowed q)
    (run : statements xs top q = .ok exit z) (ret : xs.toList = before ++ [.ret site (some (.name name))])
    (path : Aliases key before name.text) :
    ∃ l, q.locals[key]? = some l ∧ l.observation = false ∧ (z.store.typeOf l.var).1 = some q.result := by
  obtain ⟨cs,gen⟩ := (generates forms ctx).generated run
  apply answer gen.state.ready.valid
  intro σ model
  have h := gen.sound σ model
  rw [ret] at h
  exact path.identified h

theorem returned_call {fn first : Token} (forms : Forms allowed q.env xs) (ctx : Entry allowed q)
    (run : statements xs top q = .ok exit z) (callee : q.signatures[fn.text]? = some f)
    (ret : xs.toList = .bind first ann (.call fn args) :: before ++ [.ret site (some (.name name))])
    (path : Aliases first.text before name.text) : (z.store.typeOf f.result).1 = some q.result := by
  apply ((parameters forms ctx run).results _ _ callee).known _ |>.mpr
  rintro w ⟨stop,after⟩ ds ⟨_,h⟩
  rw [ret] at h
  obtain ⟨v,_,_,one,tail⟩ := next h
  cases one with
  | binding value _ _ =>
    have ty := path.identified tail
    simp [install,config] at ty
    exact value.result.trans (congrArg some ty)

end ViveProofs.Inference.Bodies.Blocks
