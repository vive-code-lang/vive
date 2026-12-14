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

open Vive.SourceSlots (operandName)

private theorem anchors (name : String → String) : Vive.Surface.Frame.mapAnchors "word" name = "word" := by
  have plain : "word".splitOn "@" = ["word"] := (Text.splitOn_one "word" '@').mpr ⟨rfl,by decide⟩
  simp [Vive.Surface.Frame.mapAnchors,plain,Id.run]

private def Before (x y : Formal) :=
  y.brand = x.brand ∧ y.live = x.live ∧ (y.name = x.name ∨ y.name = operandName x.name) ∧
    (x.type = some "word" → y.type = some "word")

private theorem relabeled (s : Signature) (at_ : y ∈ (s.relabel (Vive.Frontend.Layouts.operand labels)).formals) :
    ∃ x ∈ s.formals, Before x y := by
  have row := Layouts.Index.formal_iff.mp at_
  simp only [Signature.relabel,List.mem_map] at row
  obtain ⟨obj,m,e⟩ := row
  cases obj <;> simp only [Field.slot.injEq,reduceCtorEq] at e
  case slot x =>
    subst y
    refine ⟨x,Layouts.Index.formal_iff.mpr m,rfl,rfl,?_,fun h => by simp [h,anchors]⟩
    unfold Vive.Frontend.Layouts.operand
    dsimp only
    split <;> simp

private theorem Unbranded.bound (h : Unbranded s) (names) : Unbranded (s.bindFrames names) := by
  unfold Signature.bindFrames
  split
  · exact h
  intro x mem
  obtain ⟨item,m,eq⟩ := List.mem_map.mp mem
  cases item <;> simp only [Field.slot.injEq,reduceCtorEq] at eq
  subst x
  exact h _ m

private theorem ancestor {scope : Vive.Frontend.Layouts.Scope} (schemas : Collection ms scope.layouts) (expanded : expandDeclaration scope path d = .ok e)
    (input : d.procedure = some p) (done : e.procedure = some q) (at_ : y ∈ q.frame.formals) :
    ∃ t ns x, Expansion scope.layouts path {p with frame := p.frame.bindFrames scope.names} t ns ∧ x ∈ t.frame.formals ∧ Before x y := by
  rcases scope with ⟨⟨layouts,lookup,rfl⟩,names,roles⟩
  unfold expandDeclaration at expanded
  simp only [input] at expanded
  obtain ⟨⟨t,ns⟩,shape,post⟩ := bind_iff.mp expanded
  obtain ⟨_,_,final⟩ := bind_iff.mp post
  cases final
  have ex := (groups_iff schemas).mp (Vive.Core.Result.of_mapError shape)
  cases Option.some.inj done
  split at at_
  · obtain ⟨x,m,g⟩ := relabeled t.frame at_
    exact ⟨t,ns,x,ex,m,g⟩
  · exact ⟨t,ns,y,ex,at_,rfl,rfl,.inl rfl,id⟩

/-- A foreign role named by a Core token or by a Surface quotation
    comes from the exposed word at this position in the selected state. -/
theorem visible_operand {scope : Vive.Frontend.Layouts.Scope} (schemas : Collection ms scope.layouts) (expanded : expandDeclaration scope path d = .ok e)
    (input : d.procedure = some p) (written : Unbranded p.frame)
    (done : e.procedure = some q) (at_ : y ∈ q.frame.formals) (tag : y.brand = some id_)
    (foreign : id_.owner ≠ path)
    (usable : (∃ text, y.name ∈ Vive.Source.tokens text) ∨ Grammar.Lexer.QuoteTail '`' false (y.name.toList ++ ['`'])) :
    ∃ u role, OriginAt scope.layouts id_ u role ∧ Exposed ms id_ role.name ∧ y.live = occupancy u role ∧
      (y.name = role.name ∨ y.name = operandName role.name) ∧ y.type = some "word" := by
  obtain ⟨_,_,x,ex,m,brand,live,key,word⟩ := ancestor schemas expanded input done at_
  obtain ⟨u,role,pos,type,state,policy⟩ := ex.policy (written.bound scope.names) m (brand.symm.trans tag)
  rcases policy with ⟨public_,same⟩ | ⟨_,hidden⟩
  · obtain ⟨allowed,value⟩ := pos.exposed schemas foreign public_
    exact ⟨u,role,pos,⟨_,pos.source schemas,pos.2.1,pos.2.2.1,role,pos.2.2.2,rfl,allowed,value⟩,
      live.trans state,same ▸ key,word (type.trans value)⟩
  · simp only [hidden,hidden_operand,or_self] at key
    rw [key] at usable
    rcases usable with ⟨_,word⟩ | quoted
    · exact (unspellable _ _ _ word).elim
    · exact (unquotable _ _ quoted).elim

/-- A body is retained verbatim or rewritten using the schemas and
    member names selected when expanding this procedure's header. -/
def BodyMap (ms : List Module) (m : Module) (d : Declaration) (out : Array Vive.Source.Line) :=
  d.body = out ∨ ∃ fs p q ns, Collection ms fs ∧ d.procedure = some p ∧ Expansion fs (m.file.getD "") (issued m p) q ns ∧
    d.body.mapM (Vive.Frontend.Layouts.bindingLines (inHeader m fs p ns) ns) = .ok out

def Retained (ms : List Module) (m : Module) (d e : Declaration) :=
  SameDecl d e ∧ (Vive.Frontend.Layouts.protectedRoles d.sourceSlots = [] → BodyMap ms m d e.body ∧ ∀ q, e.procedure = some q → ∃ p, d.procedure = some p ∧
    (Fields p.frame → Prepared ms (m.file.getD "") p.frame q.frame))

def Kept (ms : List Module) (a b : Module) :=
  b.file = a.file ∧ Matches (Retained ms a) a.declarations.toList b.declarations.toList

theorem Retained.refl : Retained ms path d d :=
  ⟨.refl d,fun _ => ⟨.inl rfl,fun _ p => ⟨_,p,fun h => ⟨plain_safe h,Protocol.lexical h,.refl _,.refl h⟩⟩⟩⟩

theorem Kept.refl : Kept ms m m := ⟨rfl,Matches.refl (fun _ => Retained.refl) _⟩

private theorem read {x : Except String α} : x.mapError err = .ok y ↔ x = .ok y := by cases x <;> simp [Except.mapError]

theorem produces (schemas : Collection ms fs) (expanded : expandDeclaration (inFile m fs) (m.file.getD "") d = .ok e) :
    Retained ms m d e := by
  refine ⟨Layouts.declaration expanded,?_⟩
  intro raw
  unfold expandDeclaration at expanded
  cases first : d.procedure <;>
    simp only [first,raw,List.isEmpty_nil,Bool.not_true,Bool.false_and,Bool.and_false,Bool.false_eq_true,if_false,if_true] at expanded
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
