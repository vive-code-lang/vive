-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Qualifiers.Companions
import ViveProofs.Effects.Package.Qualifiers.Request
import ViveProofs.Effects.Package.Claims.Rendering

/-! The exact physical call generated for a public forwarding request
    uses the owner and callee selected by logical export closure. -/
namespace ViveProofs.Effects.Package.Qualifiers
open Vive.Surface Vive.Surface.Package
open Manifest (Captured)
open Claims (Claim Context Issued Rendered)
open Std (HashMap)
open Vive.Core.Result (bind_ok)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

def destination (r : ForwardTarget) := memberName r.owner.package r.owner.name r.callee

theorem selected (cap : Captured o pkg ordinary specs docs trace i) (init_ : ImportedTypes.load i.scope = .ok env)
    (alias_ : Request trace.scope i b c r base out) (decl : Issued i env.env deps c d) :
    Physical.Target d (destination r) := by
  obtain ⟨f,t,val,body,ref⟩ := reference alias_.logical
  obtain ⟨dst,closed,referred⟩ := ref.later cap alias_.closed
  have hit := (closed.member _ _).mpr alias_.resolved
  have member : r.callee ∈ dst.members := by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit]
  obtain ⟨_,_,occupied⟩ := Headers.captured cap init_ referred.known hit
  have present : memberName dst.package dst.name r.callee ∈ env.env.signatures := by
    simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,occupied]
  obtain ⟨file,_,u,fs,parsed,_,scope_,step⟩ := decl
  have free := unbound (deps := deps) referred cap.exported.1 member present (cap.lexical.labels _ file _ parsed) scope_
  obtain ⟨n,read,request_⟩ := Claims.target_name step val body
  have name := Refers.key (v := Claims.ctx i env.env deps c u fs) referred cap.exported.1 member free read
  rw [closed.header] at name
  rw [name] at request_
  exact request_

-- A header loaded from an authored public definition is already the
-- callable contract, so linking can qualify its body directly.
theorem public_function {ctx : Context} (raw : d.value = .function f) (vis : d.isPublic)
    (has : ctx.owner.members[d.name.text]? = some hdr) (pub : hdr.public) (ok : linkDeclaration ctx d = .ok out) :
    ∃ fn, out.value = .function fn ∧ out.isPublic ∧ resolvedFn ctx f (ctx.owner.schemes.contains d.name.text) = .ok fn := by
  have mem : ctx.owner.members.contains d.name.text := by simp [HashMap.contains_eq_isSome_getElem?,has]
  simp [linkDeclaration,linkFunction,raw,vis,has,mem,pub] at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,read,ok⟩ := bind_ok ok
  cases ok
  exact ⟨_,rfl,rfl,read⟩

theorem visible {c : Claim} (decl : Issued i env deps c d) (pub : c.decl.isPublic)
    (has : c.owner.members[c.decl.name.text]? = some hdr) (public_ : hdr.public) (raw : c.decl.value = .function f) :
    ∃ fn, d.value = .function fn ∧ d.isPublic ∧ fn.typeParameters = f.typeParameters ∧ fn.effects = f.effects := by
  obtain ⟨_,_,_,_,_,_,_,step⟩ := decl
  obtain ⟨fn,form,published,read⟩ := public_function raw pub has public_ step
  obtain ⟨e,_,p⟩ := Implementation.resolved read
  exact ⟨fn,form,published,p,e⟩

def Invokes (n : String) (d : Decl) :=
  Physical.Target d n ∨ ∃ fn t, d.value = .function fn ∧ t.text = n ∧ Forward.CallsAt fn d.name.toSite t

theorem calls (r : Rendered s units d out) (req : Physical.Target d n) : Invokes n out := by
  cases r with
  | same => exact .inl req
  | call val body expand =>
    obtain ⟨_,t,_,found,alias_,eq⟩ := req
    cases DeclValue.function.inj (found.symm.trans val)
    obtain ⟨rfl,_⟩ := FunctionBody.forwarding.inj (alias_.symm.trans body)
    exact .inr ⟨_,_,rfl,eq,expand.invokes⟩

theorem public_transfer (r : Rendered s units d out) : out.isPublic = d.isPublic := by cases r <;> rfl

end ViveProofs.Effects.Package.Qualifiers
