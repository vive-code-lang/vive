-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Functions
import ViveProofs.Parser.Declarations.Effects
import ViveProofs.Parser.Declarations.Exits
import ViveProofs.Parser.Declarations.Parameters

/-! Function signatures. Public and package-interface contracts require
an explicit result. A private ordinary function can omit the result
contract before a block or a concise body. A numeric template has one
binder, typed value parameters and an explicit result. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Cursor Token TypeRef FunctionDecl ParamMode ModuleRole ParamDecl ExitDecl)
open Vive.Surface.Parser (typeParameters resultContract checkTemplate signature)
open Grammar (Rule Rules Supplies)
open Grammar.Rule (literal ref optional)
local infixr:60 " ⋅ " => Rule.seq

instance : LawfulBEq ModuleRole where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction

instance : LawfulBEq ParamMode where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | contradiction

inductive Binders (role : ModuleRole) (s : Cursor) : Array Token → Cursor → Prop
  | absent (no : (token s).text ≠ "[") : Binders role s #[] s
  | single (op : (token s).text = "[") (source : role ≠ .interface)
      (name : LocatedName (advance s) n u) (cl : (token u).text = "]") :
      Binders role s #[n] (advance u)

def CanInfer (public_ : Bool) (role : ModuleRole) (bs : Array Token) (ps : Array ParamDecl) :=
  public_ = false ∧ role ≠ .interface ∧ bs = #[] ∧ ∀ p ∈ ps, p.mode = .value ∨ p.mode = .view ∨ p.type ≠ none

inductive ResultContract (pub : Bool) (role : ModuleRole) (bs : Array Token) (ps : Array ParamDecl)
    (s : Cursor) : Option TypeRef → Cursor → Prop
  | inferred (infer_ : CanInfer pub role bs ps) (body : (token s).text = "{" ∨ (token s).text = "=>") :
      ResultContract pub role bs ps s none s
  | explicit (arrow : (token s).text = "->") (ty : TypeForm (advance s) a t) :
      ResultContract pub role bs ps s (some a) t

def TemplateOK (bs : Array Token) (ps : Array ParamDecl) (res : Option TypeRef) (s : Cursor) : Prop :=
  ∀ b, bs[0]? = some b → (∀ p ∈ ps, p.mode = .value ∧ p.type ≠ none) ∧
    (∃ v, res = some (.named v) ∧ (v.text = b.text ∨ v.text = "Bool" ∨ v.text = "bool")) ∧
    ((token s).text = "{" ∨ (token s).text = "=>")

inductive PackageExits (role : ModuleRole) (s : Cursor) : Array ExitDecl → Cursor → Prop
  | source (src : role ≠ .interface) : PackageExits role s #[] s
  | package (pkg : role = .interface) (read : Exits s xs t) : PackageExits role s xs t

def EffectOK (role : ModuleRole) (effects : Option (Array Token)) (s : Cursor) : Prop :=
  role ≠ .interface → effects.isSome → (token s).text ≠ "=" ∧ (token s).text ≠ ";"

inductive Signature (pub : Bool) (role : ModuleRole) (bs : Array Token) (s : Cursor) :
    FunctionDecl → Cursor → Prop
  | declared (params : Parameters pub s ps u)
      (result : ResultContract pub role bs ps u res v) (template_ : TemplateOK bs ps res v)
      (effects : Effects v eff w) (exits : PackageExits role w xs t) (valid : EffectOK role eff t) :
      Signature pub role bs s {typeParameters := bs, params := ps, result := res, effects := eff, exits := xs} t

theorem binders_iff : Reads (typeParameters role) s bs t ↔ Binders role s bs t := by
  simp [typeParameters, locatedName_iff, -reads_identifier, reads_ite, and_assoc, exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨op,src,n,u,name,cl,rfl,rfl⟩)
    · exact .absent no
    · exact .single op src name cl
  · intro h
    cases h with
    | absent no => exact .inl ⟨no,rfl,rfl⟩
    | single op src name cl => exact .inr ⟨op,src,_,_,name,cl,rfl,rfl⟩

theorem result_iff : Reads (resultContract pub role bs ps) s res t ↔ ResultContract pub role bs ps s res t := by
  have eligible : ps.find? (!·.permitsInferredReturn) = none ↔ ∀ p ∈ ps, p.mode = .value ∨ p.mode = .view ∨ p.type ≠ none := by
    simp [Array.find?_eq_none]
    simp [ParamDecl.permitsInferredReturn, or_assoc, Option.isSome_iff_ne_none]
  simp [resultContract,Vive.Surface.Parser.opensBody,typeRef_iff,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro (⟨_,priv,src,empty,start,h⟩ | ⟨arrow,ty,ct,rfl⟩)
    · cases slot : ps.find? (!·.permitsInferredReturn) <;> simp [slot] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .inferred ⟨priv,src,empty,eligible.mp slot⟩ start
    · exact .explicit arrow ct
  · intro h
    cases h with
    | inferred infer_ start =>
      obtain ⟨priv,src,empty,values⟩ := infer_
      refine .inl ⟨by rcases start with h|h <;> simp [h],priv,src,empty,start,?_⟩
      simp [eligible.mpr values]
    | explicit arrow ty => exact .inr ⟨arrow,_,ty,rfl⟩

private theorem result_name {res : Option TypeRef} {b : Token} :
    (match res with | some (.named v) => (v.text == b.text || Vive.Surface.Intrinsic.boolean v.text) | _ => false) = true ↔
      ∃ v, res = some (.named v) ∧ (v.text = b.text ∨ v.text = "Bool" ∨ v.text = "bool") := by
  cases res with
  | none => simp
  | some ty => cases ty <;> simp [Vive.Surface.Intrinsic.boolean]

theorem checkTemplate_iff {v : Unit} : Reads (checkTemplate bs ps res) s v t ↔ TemplateOK bs ps res s ∧ s = t := by
  cases v
  let bad := fun (p : ParamDecl) => p.mode != .value || p.type.isNone
  have good : ps.find? bad = none ↔ ∀ p ∈ ps, p.mode = .value ∧ p.type ≠ none := by
    simp [bad, Array.find?_eq_none]
  simp only [TemplateOK, ← good]
  unfold bad at *
  cases binder : bs[0]? <;> cases inputs : ps.find? (fun p => p.mode != .value || p.type.isNone) <;>
    simp [checkTemplate,Vive.Surface.Parser.opensBody,binder,inputs,reads_ite,and_assoc,exists_and_left]
  intro _ _
  exact result_name

theorem signature_iff : Reads (signature pub role bs) s fn t ↔ Signature pub role bs s fn t := by
  simp [signature,params_iff,result_iff,checkTemplate_iff,effects_iff,reads_ite,exits_iff,
    and_assoc,exists_and_left]
  constructor
  · rintro ⟨ps,u,params,res,v,ct,ok,eff,w,grants,ep⟩
    rcases ep with ⟨pkg,xs,a,read,valid,rfl,rfl⟩ | ⟨src,valid,rfl,rfl⟩
    · exact .declared params ct ok grants (.package pkg read) (by simp [EffectOK,pkg])
    · exact .declared params ct ok grants (.source src) (by simpa [EffectOK] using valid)
  · rintro ⟨ps,res,check,eff,exits,ok⟩
    refine ⟨_,_,ps,_,_,res,check,_,_,eff,?_⟩
    cases exits with
    | package pkg read => exact .inl ⟨pkg,_,_,read,by simp [pkg],rfl,rfl⟩
    | source src => exact .inr ⟨src,by simpa [EffectOK] using ok,rfl,rfl⟩

theorem Binders.span (h : Binders role s bs t) : Span s t := by
  cases h with
  | absent => exact .refl
  | single _ _ name _ => exact (Span.advance.trans name.span).trans .advance

theorem ResultContract.span (h : ResultContract pub role bs ps s res t) : Span s t := by
  cases h with
  | inferred => exact .refl
  | explicit _ ty => exact Span.advance.trans ty.span.1

theorem PackageExits.span (h : PackageExits role s xs t) : Span s t := by
  cases h with
  | source => exact .refl
  | package _ read => exact read.span

theorem Signature.span (h : Signature pub role bs s fn t) : Span s t := by
  obtain ⟨ps,res,_,eff,exits,_⟩ := h
  exact ((ps.span.trans res.span).trans eff.span).trans exits.span

theorem Signature.result_required (h : Signature pub role bs s fn t)
    (required : pub = true ∨ role = .interface ∨ bs ≠ #[]) : fn.result ≠ none := by
  obtain ⟨_,res,_,_,_,_⟩ := h
  cases res with
  | explicit => simp
  | inferred infer_ _ =>
    obtain ⟨priv,src,empty,_⟩ := infer_
    simp_all

private def parameterShape := literal "[" ⋅ ref "parameter-type" ⋅ literal "]"
def binderShapes : Rules := [("parameter-type",Rule.token "IDENT"),("parameters",parameterShape)]
def resultShape := literal "->" ⋅ ref "result-type"
def resultShapes : Rules := [("result-type",ref "type")]
def valueSignatureShape := paramsShape ⋅ optional resultShape ⋅ optional (ref "effects")
def packageSignatureShape := paramsShape ⋅ resultShape ⋅ optional (ref "effects") ⋅ exitsShape

def signatureShapes := binderShapes ++ (paramShapes ++ (typeShapes ++ (resultShapes ++ (effectShapes ++ exitShapes))))

theorem signature_rules (ok : Supplies g signatureShapes) :
    Supplies g binderShapes ∧ Supplies g paramShapes ∧ Supplies g typeShapes ∧ Supplies g resultShapes ∧
    Supplies g effectShapes ∧ Supplies g exitShapes := by
  simpa only [signatureShapes,Grammar.supplies_append] using ok

theorem Binders.syntax (h : Binders role s bs t) (rules : Supplies g binderShapes) (plain : PlainNames s) :
    Syntax g (optional (ref "parameters")) s t := by
  cases h with
  | absent => exact .absent
  | single op _ name cl =>
    have param := (name.syntax plain.advance).grant (rules "parameter-type" _ (by simp [binderShapes]))
    exact (((Syntax.literal op).seq (param.seq (Syntax.literal cl))).grant
      (rules "parameters" parameterShape (by simp [binderShapes]))).present

private theorem ResultContract.given (h : ResultContract pub role bs ps s res t)
    (required : res ≠ none) (rules : Supplies g resultShapes) (types : Supplies g typeShapes) (plain : PlainNames s) :
    Syntax g resultShape s t := by
  cases h with
  | inferred => contradiction
  | explicit arrow ty =>
    exact (Syntax.literal arrow).seq ((ty.grammar types plain.advance).grant (rules "result-type" _ (by simp [resultShapes])))

theorem ResultContract.syntax (h : ResultContract pub role bs ps s res t)
    (rules : Supplies g resultShapes) (types : Supplies g typeShapes) (plain : PlainNames s) :
    Syntax g (optional resultShape) s t := by
  cases res with
  | none => cases h; exact .absent
  | some a => exact (h.given (by simp) rules types plain).present

theorem Signature.syntax (h : Signature pub role bs s fn t) (noExits : role ≠ .interface)
    (ok : Supplies g signatureShapes) (plain : PlainNames s) : Syntax g valueSignatureShape s t := by
  obtain ⟨_,params,types,results,effects,_⟩ := signature_rules ok
  obtain ⟨ps,res,_,eff,exits,_⟩ := h
  have here := plain.span ps.span
  cases exits with
  | package => contradiction
  | source =>
    exact (params_syntax ps params types plain).seq ((res.syntax results types here).seq (eff.syntax effects))

theorem Signature.package (h : Signature pub .interface bs s fn t)
    (ok : Supplies g signatureShapes) (plain : PlainNames s) : Syntax g packageSignatureShape s t := by
  obtain ⟨_,params,types,results,effects,exitRules⟩ := signature_rules ok
  have required := h.result_required (.inr (.inl rfl))
  obtain ⟨ps,res,_,eff,exits,_⟩ := h
  have here := plain.span ps.span
  cases exits with
  | source => contradiction
  | package _ read =>
    exact (params_syntax ps params types plain).seq ((res.given required results types here).seq
      ((eff.syntax effects).seq (read.syntax exitRules ((here.span res.span).span eff.span))))

end ViveProofs.Parser.Declarations
