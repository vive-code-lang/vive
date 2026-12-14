-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Scope
import ViveProofs.CoreSyntax.Layouts.Declaration

/-! Foreign words in physical signatures retain evidence of the
    exposing declaration, including exact field position and owner. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Field Formal Signature Module Declaration)
open Vive.Core.IR (FieldIdentity)
open Vive.FrameSyntax (Frame)
open Vive.Frontend.Layouts (groups expandDeclaration expandModule)
open Layouts (Matches SameDecl)
open Header (bind_iff)

def Exposed (ms : List Module) (id_ : FieldIdentity) (name : String) :=
  ∃ f : Frame, Origin ms f ∧ id_.frame = f.name ∧ id_.owner = f.origin ∧
    ∃ x, f.fields[id_.index]? = some x ∧ x.name = name ∧ name ∈ f.exposed ∧ x.type = some "word"

def Safe (ms : List Module) (path : String) (s : Signature) :=
  ∀ f ∈ s.formals, ∀ id_ src, f.brand = some id_ → id_.owner ≠ path → f.name ∈ Vive.Source.tokens src →
    Exposed ms id_ f.name ∧ f.type = some "word"

theorem Expansion.safe (ex : Expansion fs path p q ns) (schemas : Collection ms fs) (source : Fields p.frame) :
    Safe ms path q.frame := by
  intro f mem id_ src brand foreign spelled
  obtain ⟨u,x,orig,name_,grant,k,t⟩ := ex.foreign schemas source mem brand foreign spelled
  exact ⟨⟨u.frame,orig.source schemas,orig.2.1,orig.2.2.1,x,orig.2.2.2,name_,name_ ▸ grant,k⟩,t⟩

theorem plain_safe (original : Fields s) : Safe ms path s := by
  intro f mem _ _ tag
  have no := (original _ (Layouts.Index.formal_iff.mp mem)).2
  rw [no] at tag
  cases tag

structure Prepared (ms : List Module) (path : String) (original revised : Signature) : Prop where
  safe : Safe ms path revised
  lexical : Protocol.Lexical revised
  markers : Protocol.SameMarkers original revised
  individuals : Individuals original revised

/-- A body is retained verbatim or rewritten using the schemas and
    member names selected when expanding this procedure's header. -/
def BodyMap (ms : List Module) (m : Module) (d : Declaration) (out : Array Vive.Source.Line) :=
  d.body = out ∨ ∃ fs p q ns, Collection ms fs ∧ d.procedure = some p ∧ Expansion fs (m.file.getD "") (issued m p) q ns ∧
    d.body.mapM (Vive.Frontend.Layouts.bindingLines (inFile m fs) ns) = .ok out

def Retained (ms : List Module) (m : Module) (d e : Declaration) :=
  SameDecl d e ∧ BodyMap ms m d e.body ∧ ∀ q, e.procedure = some q → ∃ p, d.procedure = some p ∧
    (Fields p.frame → Prepared ms (m.file.getD "") p.frame q.frame)

def Kept (ms : List Module) (a b : Module) :=
  b.file = a.file ∧ Matches (Retained ms a) a.declarations.toList b.declarations.toList

theorem Retained.refl : Retained ms path d d :=
  ⟨.refl d,.inl rfl,fun _ p => ⟨_,p,fun h => ⟨plain_safe h,Protocol.lexical h,.refl _,.refl h⟩⟩⟩

theorem Kept.refl : Kept ms m m := ⟨rfl,Matches.refl (fun _ => Retained.refl) _⟩

private theorem read {x : Except String α} : x.mapError err = .ok y ↔ x = .ok y := by cases x <;> simp [Except.mapError]

theorem produces (schemas : Collection ms fs) (expanded : expandDeclaration (inFile m fs) (m.file.getD "") d = .ok e) :
    Retained ms m d e := by
  refine ⟨Layouts.declaration expanded,?_⟩
  unfold expandDeclaration at expanded
  cases first : d.procedure <;> simp only [first] at expanded
  case none =>
    cases expanded
    refine ⟨.inl rfl,?_⟩
    intro q parsed
    rw [first] at parsed
    cases parsed
  case some p =>
    obtain ⟨⟨p',ns⟩,shape,post⟩ := bind_iff.mp expanded
    obtain ⟨_,body,final⟩ := bind_iff.mp post
    cases final
    have e := (groups_iff schemas).mp (read.mp shape)
    refine ⟨.inr ⟨fs,p,p',ns,schemas,first,e,body⟩,?_⟩
    intro q parsed
    cases Option.some.inj parsed
    refine ⟨p,rfl,fun valid => ?_⟩
    have typed := valid.bound (frameLabels m)
    obtain ⟨fields_,markers⟩ := Protocol.expansion schemas typed e
    exact ⟨e.safe schemas typed,fields_,(valid.markers _).trans markers,(e.individuals schemas typed).unbound⟩

theorem produced (schemas : Collection ms fs) (expand : expandModule fs m = .ok t) : Kept ms m t := by
  obtain ⟨_,map,eq⟩ := bind_iff.mp expand
  cases eq
  exact ⟨rfl,Matches.array (fun _ _ h => produces schemas h) map⟩

end ViveProofs.CoreSyntax.Schemas.Groups
