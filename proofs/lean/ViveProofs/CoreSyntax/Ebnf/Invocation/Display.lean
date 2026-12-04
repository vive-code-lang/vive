-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Invocation.Forms

/-! Relate physical words to their expanded grammar terminals.
    The permit and each member of an argument cut have their
    own terminal groups. All targets and edges stay literal. -/
namespace ViveProofs.CoreSyntax.Ebnf.Invocation
open Grammar (Rules)
open Header (Name)

inductive Arguments (g : Rules) : List String → List String → Prop where
  | omitted : Arguments g [] []
  | given (e : Bool) (shape : CutRule.Render g ws ts) : Arguments g (marker e ++ ws) (marker e ++ ts)

theorem arguments_iff (r : CutRule g) : Accepts g operands terms ↔ ∃ args, Arguments g args terms := by
  rw [operands,optional]
  constructor
  · rintro (rfl|h)
    · exact ⟨[],.omitted⟩
    obtain ⟨_,_,rfl,s,c⟩ := sequence.mp h
    obtain ⟨e,rfl⟩ := markers_iff.mp s
    obtain ⟨_,shape⟩ := (CutRule.derive_iff r).mp c
    exact ⟨_,.given e shape⟩
  · rintro ⟨_,op⟩
    cases op with
    | omitted => exact .inl rfl
    | given e shape =>
      exact .inr (.seq (markers_iff.mpr ⟨e,rfl⟩) ((CutRule.derive_iff r).mpr ⟨_,shape⟩))

theorem cut_iff (r : Ruleset g) : (∃ terms, CutRule.Render g words terms) ↔ CutRule.Syntax words := by
  rw [←CutRule.syntax_iff r.cut r.frames]
  constructor
  · rintro ⟨ts,h⟩; exact ⟨ts,(CutRule.derive_iff r.cut).mpr ⟨_,h⟩,h⟩
  · rintro ⟨ts,_,h⟩; exact ⟨ts,h⟩

theorem inputs_iff (r : Ruleset g) : (∃ terms, Arguments g words terms) ↔ Inputs words := by
  constructor
  · rintro ⟨_,a⟩
    cases a with
    | omitted => exact .inl rfl
    | given e render => exact .inr ⟨e,_,rfl,(cut_iff r).mp ⟨_,render⟩⟩
  · rintro (rfl|⟨e,_,rfl,args⟩)
    · exact ⟨_,.omitted⟩
    obtain ⟨_,shape⟩ := (cut_iff r).mpr args
    exact ⟨_,.given e shape⟩

inductive Display (g : Rules) : List String → List String → Prop where
  | invoke (mode : Accepts g opcode op) (callee : Name f) (inputs : Arguments g args ts) (to_ : Destinations e) :
      Display g (pack op :: f :: (args ++ e.words)) (op ++ f :: (ts ++ e.words))
  | tail (callee : Name f) (inputs : Arguments g args ts) : Display g ("tail" :: f :: args) ("tail" :: f :: ts)
  | fork (l : Name left) (r : Name right) (cut : CutRule.Render g args ts) (ok : Name y) (err : Name n) :
      Display g ("fork" :: left :: right :: "with" :: (args ++ ["->",y,n]))
        ("fork" :: left :: right :: "with" :: (ts ++ ["->",y,n]))
  | dispatch (tag : Name index) (arms : Targets ts) (cut : CutRule.Render g args vs)
      (ok : Name y) (err : Name n) (other : Fallback miss) :
      Display g ("dispatch" :: index :: "in" :: (ts ++ "with" :: (args ++ "->" :: y :: n :: miss.toList)))
        ("dispatch" :: index :: "in" :: (ts ++ "with" :: (vs ++ "->" :: y :: n :: miss.toList)))
  | taildispatch (tag : Name index) (arms : Targets ts) (err : Name miss) :
      Display g ("taildispatch" :: index :: "in" :: (ts ++ ["->",miss])) ("taildispatch" :: index :: "in" :: (ts ++ ["->",miss]))

theorem form_iff (r : Ruleset g) : (∃ terms, Display g source terms) ↔ Form source := by
  constructor
  · rintro ⟨_,src⟩
    cases src with
    | invoke m n ins edge => exact .invoke ((opcode_iff r.permit).mp ⟨_,m,rfl⟩) n ((inputs_iff r).mp ⟨_,ins⟩) edge
    | tail n ins => exact .tail n ((inputs_iff r).mp ⟨_,ins⟩)
    | fork l w cut y n => exact .fork l w ((cut_iff r).mp ⟨_,cut⟩) y n
    | dispatch t arms cut y n u => exact .dispatch t arms ((cut_iff r).mp ⟨_,cut⟩) y n u
    | taildispatch t arms err => exact .taildispatch t arms err
  · intro source
    cases source with
    | invoke m n ins edge =>
      obtain ⟨_,mode,rfl⟩ := (opcode_iff r.permit).mpr m
      obtain ⟨_,args⟩ := (inputs_iff r).mpr ins
      exact ⟨_,.invoke mode n args edge⟩
    | tail n ins =>
      obtain ⟨_,args⟩ := (inputs_iff r).mpr ins
      exact ⟨_,.tail n args⟩
    | fork l w inputs y n =>
      obtain ⟨_,cut⟩ := (cut_iff r).mpr inputs
      exact ⟨_,.fork l w cut y n⟩
    | dispatch t arms inputs y n u =>
      obtain ⟨_,cut⟩ := (cut_iff r).mpr inputs
      exact ⟨_,.dispatch t arms cut y n u⟩
    | taildispatch t arms err => exact ⟨_,.taildispatch t arms err⟩

end ViveProofs.CoreSyntax.Ebnf.Invocation
