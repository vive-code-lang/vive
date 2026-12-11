-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Provider.Lexical
import ViveProofs.CoreSyntax.Ebnf.ProcedureLine
import ViveProofs.CoreSyntax.Physical.Provider.Typed

/-! Visibility, trust mode, name, target and provider annotations
    precede the three physical frame clauses. -/
namespace ViveProofs.CoreSyntax.Ebnf.Provider
open Vive.Source (ForeignBinding)
open Grammar.Rule (ref)
open Header (providerMode annotations)
open ProcedureLine (visibility)

def before (hidden : Bool) (b : ForeignBinding) :=
  visibility hidden ++ (["foreign","trusted"] ++ (providerMode b.mode ++ (["proc",b.procedure.name] ++
    (targetWords b.target ++ annotations b.callback b.effect b.abi))))

theorem source (parse : Header.Foreign ws b) (hidden : Bool) :
    ∃ args, visibility hidden ++ ws = before hidden b ++ args ∧ Header.Frame args b.procedure.frame := by
  cases parse with
  | region eq _ sig => exact ⟨_,by simp [eq,before,targetWords,providerMode,annotations,Header.callbackWords,
      Header.effectWords,Header.abiWords,List.append_assoc],sig⟩
  | provider kind _ sig =>
    refine ⟨_,?_,sig⟩
    cases kind <;> simp [before,targetWords,List.append_assoc]

private theorem visible (hidden : Bool) : Written g (.optional (.literal "private")) (visibility hidden) := by
  cases hidden
  · exact Written.absent
  · exact (Written.lit "private").present

theorem Rules.introduction (r : Rules g) (l : Lexical b) (symbol : Header.ForeignHead mode proc tail ws b.target) :
    Written g head (before hidden b) := by
  have options_ := (r.target symbol l.target).seq ((via l.callback).seq ((r.effects l.effect).seq (schema l.abi)))
  have proc := (Written.lit "proc").seq ((Written.generic (.inr l.declaration)).seq options_)
  have mode : Accepts g (ref "foreign-mode") (providerMode b.mode) := (provider_mode_iff r.modes).mpr ⟨_,rfl⟩
  exact (visible hidden).seq ((Written.lit "foreign").seq ((Written.lit "trusted").seq ((Written.ofWords mode).seq proc)))

private theorem writtenExtent (h : Header.Name b ∨ b = "1" ∨ b = "-") : Written g extent [b] := by
  rcases h with named | rfl | rfl
  · exact (Written.name named).left
  · exact (Written.lit "1").left.right
  · exact (Written.lit "-").right.right

theorem Rules.provider (r : Rules g) (shape : Header.Foreign ws b) (l : Lexical b) :
    Framed g (ref "storage-foreign") (visibility hidden ++ ws) b.procedure.frame := by
  obtain ⟨_,eq,frame⟩ := source shape hidden
  rw [eq]
  cases shape with
  | provider symbol _ =>
    exact framed (r.introduction l symbol) frame r.methods (r.forms _ foreign (by simp [shapes]))
  | region _ _ _ =>
    have names := l.target
    simp only [Target, Vive.Core.RegionOp.fields_ofFields] at names
    have fields : Written g _ _ := (Written.lit "region").seq ((Written.name names.1).seq ((writtenExtent names.2).seq (via l.callback)))
    have proc := (Written.lit "proc").seq ((Written.generic (.inr l.declaration)).seq fields)
    have mode := (Written.lit "nounwind").seq ((Written.lit "noescape").seq proc)
    have intro_ := (visible hidden).seq ((Written.lit "foreign").seq ((Written.lit "trusted").seq mode))
    apply framed _ frame r.methods (r.forms _ region (by simp [shapes]))
    simpa [before,targetWords,providerMode,annotations,Header.effectWords,Header.abiWords,List.append_assoc] using intro_

def Declaration (g : Grammar.Rules) (words : List String) (b : ForeignBinding) :=
  ∃ hidden ws, words = visibility hidden ++ ws ∧ Header.Foreign ws b ∧ Lexical b ∧
    Framed g (ref "storage-foreign") words b.procedure.frame

def starts : List String → Bool
  | "foreign" :: _ | "private" :: "foreign" :: _ => true
  | _ => false

theorem starts_iff : starts ws ↔ Physical.Provider.Head ws := by
  constructor
  · intro h
    unfold starts at h
    split at h <;> simp_all [Physical.Provider.Head]
  · rintro ⟨_,rfl | rfl⟩ <;> rfl

theorem Rules.declaration_iff (r : Rules g) (raw : (d : Vive.Source.Declaration).procedure = none) :
    starts d.header.words ∧ d.foreignBinding = .ok b ∧ valid b ↔ Declaration g d.header.words b := by
  rw [starts_iff,Header.foreignBinding_iff raw,valid_iff]
  constructor
  · rintro ⟨tag,h,l⟩
    have eq : ∃ hidden, d.header.words = visibility hidden ++ d.words := by
      obtain ⟨_,e|e⟩ := tag
      · exact ⟨false,by simp [visibility,Vive.Source.Declaration.words,e]⟩
      · exact ⟨true,by simp [visibility,Vive.Source.Declaration.words,e]⟩
    obtain ⟨hidden,eq⟩ := eq
    exact ⟨hidden,d.words,eq,h,l,by rw [eq]; exact r.provider h l⟩
  · rintro ⟨hidden,ws,words,h,l,_⟩
    obtain ⟨args,rfl⟩ := h.prefix_
    have head : d.words = "foreign" :: args := by
      cases hidden <;> simp [Vive.Source.Declaration.words,visibility,words]
    rw [head]
    refine ⟨⟨args,?_⟩,h,l⟩
    cases hidden <;> simp [visibility,words]

end ViveProofs.CoreSyntax.Ebnf.Provider
