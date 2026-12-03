-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Collection
import ViveProofs.Effects.Package.Query

/-! A logical header's concrete effect array is read directly from
    the authored declaration or inherited from its public leaf. -/
namespace ViveProofs.Effects.Package.Collection
open Vive.Surface
open Vive.Surface.Package
open ViveProofs.Json (field?)
open Transport (effects Reported exported exported_iff)
open Signatures (qualified)

def names (f : FunctionDecl) := (f.effects.getD #[]).map (·.text)

theorem Includes.public_member (c : Includes body u m) (closed : Closed s m out) (src : d ∈ u.declarations)
    (fn : d.value = .function f) (pub : d.isPublic) (concrete_ : f.typeParameters = #[]) (direct : ¬alias f) :
    ∃ r, f.result = some r ∧ Typed f ∧ header d f r ∈ exported out := by
  obtain ⟨r,ret,t,order,hit⟩ := c.authored src fn (by simp [concrete,pub,concrete_]) direct
  refine ⟨r,ret,t,exported_iff.mpr ⟨d.name.text,?_,?_,pub⟩⟩
  · rw [closed.header]; exact order
  · exact (closed.member _ _).mpr (.member (congrArg Prod.fst hit))

theorem query_authored (c : Includes body u m) (closed : Closed s m out) (sent : field? logical out.origin = some out.api)
    (src : d ∈ u.declarations) (fn : d.value = .function f) (pub : d.isPublic) (concrete_ : f.typeParameters = #[]) (direct : ¬alias f)
    (req : request = none ∨ request = some (qualified out d.name.text))
    (ok : callableSignatures out.package logical request = .ok output) : Reported output (qualified out d.name.text) (names f) := by
  obtain ⟨_,_,_,published⟩ := c.public_member closed src fn pub concrete_ direct
  exact Transport.query sent published req ok

theorem Includes.public_alias (c : Includes body u m) (closed : Closed s m out) (request : SourceAlias body u d) :
    ∃ f ∈ exported out, f.name.text = d.name.text ∧ ∃ owner n target, Below s (owner,n) (m,d.name.text) ∧
      Known s owner ∧ owner.members[n]? = some target ∧ target.public ∧ f.effects = target.effects := by
  obtain ⟨order,entry⟩ := c.request request
  exact Transport.sent_alias closed (congrArg Prod.fst entry) (congrArg Prod.snd entry) rfl order

theorem query_forward (c : Includes body u m) (closed : Closed s m out) (sent : field? logical out.origin = some out.api)
    (forward : SourceAlias body u d) (req : request = none ∨ request = some (qualified out d.name.text))
    (ok : callableSignatures out.package logical request = .ok output) :
    ∃ owner n target, Below s (owner,n) (m,d.name.text) ∧ Known s owner ∧ owner.members[n]? = some target ∧
      target.public ∧ Reported output (qualified out d.name.text) (effects target) := by
  obtain ⟨order,entry⟩ := c.request forward
  exact Transport.query_alias closed sent (congrArg Prod.fst entry) (congrArg Prod.snd entry) rfl order req ok

end ViveProofs.Effects.Package.Collection
