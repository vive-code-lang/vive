-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Origin
import ViveProofs.Effects.Package.Grants.Parser
import ViveProofs.Effects.Package.Manifest.Schemes
import ViveProofs.Effects.Package.Qualifiers.Link

/-! A public authored function in the ordinary member table is
    monomorphic. Its grant is the one in its header. A public alias
    takes its grant from the same named callee in both registries. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Manifest (Captured)
open Claims (Claim Issued)
open Qualifiers (Request destination)
open Std (HashMap)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem ground (cap : Captured o pkg ordinary specs docs trace i) (decl : Issued i env deps c d)
    (slot : c.owner.members[c.decl.name.text]? = some hdr) (pub : c.decl.isPublic) (fn : c.decl.value = .function f) :
    f.typeParameters = #[] := by
  by_cases closed : f.typeParameters = #[]
  · exact closed
  obtain ⟨file,owner,u,_,parsed,mem,_⟩ := decl
  obtain ⟨m,_,hit,post⟩ := cap.published file parsed mem ⟨rfl,pub,f,fn,closed⟩
  rw [Except.ok.inj (hit.symm.trans owner)] at post
  rw [HashMap.getElem?_eq_none post.1.1] at slot
  cases slot

theorem target (cap : Captured o pkg ordinary specs docs trace i) (req : Request trace.scope i b c r base out) :
    Promise i.scope (destination r) out.effects := by
  have pub : base.public := by
    cases req.resolved with
    | member h => exact req.logical.public h
    | alias _ _ _ _ p => exact p.public
  obtain ⟨_,_,_,_,ref⟩ := Qualifiers.reference req.logical
  obtain ⟨v,closed,name⟩ := ref.later cap req.closed
  refine ⟨v,r.callee,base,name.known,(closed.member _ _).mpr req.resolved,pub,?_,req.projection.effects⟩
  rw [closed.header]
  rfl

theorem public_match (cap : Captured o pkg ordinary specs docs trace i) (init : ImportedTypes.load i.scope = .ok env)
    (issued_ : Issued i env.env deps c d) (slot : c.owner.members[c.decl.name.text]? = some hdr) (pub : hdr.public)
    (source_ : c.decl.value = .function f) (visible : c.decl.isPublic) (linked_ : d.value = .function g) : Matches i.scope g hdr.effects := by
  have concrete : Collection.concrete true c.decl f := by simp [Collection.concrete,visible,ground cap issued_ slot visible source_]
  obtain ⟨v,decl,_,_,copy⟩ := Qualifiers.visible issued_ visible slot pub source_
  cases DeclValue.function.inj (decl.symm.trans linked_)
  obtain ⟨b,at_,e,u,h⟩ := origin_of cap issued_
  have ready := cap.catalog.admitted b at_
  by_cases forward : Collection.alias f
  · have want : Qualifiers.Source b c.file c.decl :=
      ⟨e,h.file,h.event,u,by rw [←h.event]; exact h.unit,h.declaration,f,source_,concrete,forward⟩
    obtain ⟨m,r,base,out,req⟩ := Qualifiers.request cap at_ want
    have same_ : m = c.owner := Except.ok.inj (req.claim.2.1.symm.trans issued_.2.1)
    rw [same_] at req
    have assigned := Qualifiers.selected cap init req issued_
    obtain ⟨fn,t,bs,val,link,key_⟩ := assigned
    cases DeclValue.function.inj (val.symm.trans linked_)
    obtain ⟨_,parsed⟩ := ready.file h.file h.unit
    have empty := unannotated parsed h.declaration source_
    obtain ⟨raw,src,orig,body,_⟩ := Qualifiers.reference req.logical
    cases DeclValue.function.inj (orig.symm.trans source_)
    have expected := target cap req
    rw [Option.some.inj (req.member.symm.trans slot),←key_] at expected
    exact .inherited link (copy.trans (empty src _ body)) expected
  obtain ⟨ret,_,_,_,got⟩ := (ready.includes (.source h.file h.unit)).authored h.declaration source_ concrete forward
  have header : b.catalog.members[c.decl.name.text]? = some (Collection.header c.decl f ret) := congrArg Prod.fst got
  have eq := Option.some.inj (slot.symm.trans ((h.registered.member _ _).mpr (.member header)))
  obtain ⟨_,_,_,read⟩ := issued_.link
  obtain ⟨_,fn,val,keep⟩ := Claims.callable read source_
  cases DeclValue.function.inj (val.symm.trans linked_)
  have leaf : Physical.Plain f.body := by intro t bs bad; simp [Collection.alias,bad] at forward
  exact .declared (by rw [copy,eq]; rfl) (.inl (keep leaf))

end ViveProofs.Effects.Package.Grants
