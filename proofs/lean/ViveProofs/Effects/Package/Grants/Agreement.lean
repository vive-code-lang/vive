-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Source

/-! Every physical candidate at a public shared symbol either
    carries its public grant or invokes a public target carrying
    that grant. This also covers private paired implementations. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Manifest (Captured)
open Claims (Issued)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

def Explicit (d : Decl) (f : FunctionDecl) := (d.isPublic ∧ f.typeParameters = #[]) ∨ f.effects.isSome

theorem paired (link : Implementation.Link ctx src header impl ps r) (val : r.value = .function f) :
    Matches s f header.effects ∧ Explicit r f := by
  obtain ⟨_,_,decl,bound,_⟩ := link.entry
  cases DeclValue.function.inj (decl.symm.trans val)
  have ann : f.effects.isSome := by rw [bound.1];rfl
  exact ⟨.declared (by rw [bound.1];rfl) (.inr ann),.inr ann⟩

theorem matched (cap : Captured o pkg ordinary specs docs trace i) (init : ImportedTypes.load i.scope = .ok env)
    (issued_ : Issued i env.env deps c d) (slot : c.owner.members[c.decl.name.text]? = some hdr) (pub : hdr.public)
    (linked_ : d.value = .function g) : Matches i.scope g hdr.effects ∧ Explicit d g := by
  obtain ⟨ctx,owner,_,step⟩ := issued_.link
  have hit : ctx.owner.members[c.decl.name.text]? = some hdr := by rw [owner]; exact slot
  rcases Claims.original_function step ⟨g,linked_⟩ with ⟨f,form⟩|⟨ps,xs,form⟩
  · by_cases vis : c.decl.isPublic
    · obtain ⟨fn,decl,isPub,ps,_⟩ := Qualifiers.visible issued_ vis slot pub form
      cases DeclValue.function.inj (decl.symm.trans linked_)
      exact ⟨public_match cap init issued_ slot pub form vis linked_,.inl ⟨isPub,ps.trans (ground cap issued_ slot vis form)⟩⟩
    have visible := (cap.lexical.owners _ issued_.1 _ issued_.2.1).1
    have free := (cap.valid_names visible).visible slot pub
    rw [←owner] at free
    exact paired (Implementation.separate ⟨form,by simp [vis],free,hit⟩ step).2 linked_
  obtain ⟨h,found,bound⟩ := Implementation.implements form step
  cases Option.some.inj (found.symm.trans hit)
  exact paired bound linked_

def ExplicitUnits (s : Scope) (units : Forwarding.Units) := ∀ p d f xs, Physical.Present units p d → d.value = .function f →
  Promise s d.name.text xs → Matches s f xs ∧ Explicit d f

theorem ExplicitUnits.agreed (h : ExplicitUnits s units) : Agreed s units := fun p d f v at_ fn claim => (h p d f v at_ fn claim).1

theorem units (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out) :
    ExplicitUnits i.scope t.inputs := by
  intro p d f _ at_ proc dep
  obtain ⟨owner,n,h,known,slot,pub,phys,rfl⟩ := dep
  obtain ⟨file,src,_,decl,eq,_⟩ := raw cap run known slot pub at_ ⟨f,proc⟩ phys
  rw [←eq] at slot
  exact matched cap run.imported decl slot pub proc

theorem table (cap : Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (load : Forwarding.declarations t.inputs i.scope = .ok ds) : Table i.scope ds := (units cap run).agreed.table cap.exported.1 load

end ViveProofs.Effects.Package.Grants
