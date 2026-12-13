-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import ViveProofs.CoreSyntax.Ebnf.Provider.Lexical
import ViveProofs.CoreSyntax.Ebnf.ProcedureLine
import ViveProofs.CoreSyntax.Physical.Provider.Typed

/-! Visibility, trust mode, name, target and provider annotations
    precede the three physical frame clauses. -/
namespace ViveProofs.CoreSyntax.Ebnf.Provider
open Vive.Source (ForeignBinding)
open Grammar.Rule (ref)
open Header (providerMode annotations)

def visibility (hidden : Bool) := if hidden then [] else ["pub"]

def modeWords (mode : Vive.Core.ForeignMode) : Vive.Core.NativeLeaf → List String
  | .region _ => ["region"]
  | .indirect _ => "vtable" :: providerMode mode
  | _ => "c" :: providerMode mode

def before (hidden : Bool) (b : ForeignBinding) :=
  visibility hidden ++ (["extern"] ++ (modeWords b.mode b.target ++ (["proc",b.procedure.name,"="] ++
    (targetWords b.target ++ annotations b.callback b.effect b.abi))))

theorem source (parse : Header.Foreign ws b) (hidden : Bool) :
    ∃ args, visibility hidden ++ ws = before hidden b ++ args ∧ Header.Frame args b.procedure.frame := by
  cases parse with
  | region eq _ sig => exact ⟨_,by simp [eq,before,modeWords,targetWords,providerMode,annotations,Header.callbackWords,
      Header.effectWords,Header.abiWords,List.append_assoc],sig⟩
  | provider kind _ sig =>
    refine ⟨_,?_,sig⟩
    cases kind <;> simp [before,modeWords,targetWords,List.append_assoc]

private theorem visible (hidden : Bool) : Written g (.optional (.literal "pub")) (visibility hidden) := by
  cases hidden
  · exact (Written.lit "pub").present
  · exact Written.absent

private theorem modePrefix (r : Rules g) (symbol : Header.ForeignHead mode proc tail ws target)
    (written : Written g p words) :
    Written g (.seq abiKind (.seq (ref "foreign-mode") p)) (modeWords m target ++ words) := by
  have role : Accepts g (ref "foreign-mode") (providerMode m) := (provider_mode_iff r.modes).mpr ⟨_,rfl⟩
  cases symbol with
  | external => exact (Written.lit "c").left.seq ((Written.ofWords role).seq written)
  | indirect => exact (Written.lit "vtable").right.seq ((Written.ofWords role).seq written)

theorem Rules.introduction (r : Rules g) (l : Lexical b) (symbol : Header.ForeignHead mode proc tail ws b.target) :
    Written g head (before hidden b) := by
  have options_ := (r.target symbol l.target).seq ((via l.callback).seq ((r.effects l.effect).seq (schema l.abi)))
  have proc := (Written.lit "proc").seq ((Written.generic (.inr l.declaration)).seq ((Written.lit "=").seq options_))
  exact (visible hidden).seq ((Written.lit "extern").seq (modePrefix r symbol proc))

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
    have fields : Written g _ _ := (Written.lit "=").seq ((Written.name names.1).seq ((writtenExtent names.2).seq (via l.callback)))
    have proc := (Written.lit "proc").seq ((Written.generic (.inr l.declaration)).seq fields)
    have intro_ := (visible hidden).seq ((Written.lit "extern").seq ((Written.lit "region").seq proc))
    apply framed _ frame r.methods (r.forms _ region (by simp [shapes]))
    simpa [before,modeWords,targetWords,providerMode,annotations,Header.effectWords,Header.abiWords,List.append_assoc] using intro_

def Declaration (g : Grammar.Rules) (words : List String) (b : ForeignBinding) :=
  ∃ hidden ws, words = visibility hidden ++ ws ∧ Header.Foreign ws b ∧ Lexical b ∧
    Framed g (ref "storage-foreign") words b.procedure.frame

def starts : List String → Bool
  | "extern" :: _ | "pub" :: "extern" :: _ => true
  | _ => false

def declared (line : Vive.Source.Line) : Vive.Source.Declaration :=
  {header := {line with content := .text (Vive.Source.visibleHeader line.words)}}

private theorem strip {line : Vive.Source.Line} (h : line.words = visibility hidden ++ "extern" :: args) :
    starts line.words ∧ (declared line).words = "extern" :: args := by
  unfold declared Vive.Source.Declaration.words
  simp only [h]
  cases hidden <;> exact ⟨rfl,rfl⟩

theorem Rules.declaration_iff (r : Rules g) (line : Vive.Source.Line) :
    starts line.words ∧ (declared line).foreignBinding = .ok b ∧ valid b ↔ Declaration g line.words b := by
  rw [Header.foreignBinding_iff (d := declared line) rfl,valid_iff]
  constructor
  · rintro ⟨tag,h,l⟩
    have eq : ∃ hidden args, line.words = visibility hidden ++ "extern" :: args := by
      unfold starts at tag
      split at tag <;> try contradiction
      · exact ⟨true,_,by assumption⟩
      · exact ⟨false,_,by assumption⟩
    obtain ⟨hidden,args,eq⟩ := eq
    rw [(strip eq).2] at h
    exact ⟨hidden,_,eq,h,l,by rw [eq]; exact r.provider h l⟩
  · rintro ⟨hidden,ws,words,h,l,_⟩
    obtain ⟨args,rfl⟩ := h.prefix_
    obtain ⟨head,eq⟩ := strip words
    exact ⟨head,by rw [eq]; exact h,l⟩

end ViveProofs.CoreSyntax.Ebnf.Provider
