-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Emission.Rows
import ViveProofs.Effects.Package.Authored

/-! The published header links source bounds to both loaded members
    and the selected compact query, after resident adjustments. -/
namespace ViveProofs.Effects.Package.Emission
open Vive.Surface
open Vive.Surface.Package
open ViveProofs.Json (field?)
open Signatures (qualified)
open Transport (Agreement effects exported Reported)

def Sent (logical : Lean.Json) (m : Interface) := ∃ scope env, field? logical m.origin = some (view scope env m).api

private theorem agreed (exposed : g = {f with params := g.params}) : Agreement f g := by
  rw [exposed]
  exact ⟨rfl,rfl,rfl⟩

private theorem transfer (a : Agreement f g) (b : Agreement g h) : Agreement f h :=
  ⟨b.name.trans a.name,b.public.trans a.public,b.effects.trans a.effects⟩

theorem Sent.loaded (send : Sent logical m) (src : f ∈ exported m) (read : field? logical m.origin = some j)
    (ok : Interface.fromApi j = .ok out) :
    ∃ g, out.members[f.name.text]? = some g ∧ g ∈ exported out ∧ f.name.text ∉ out.privateFinalizers ∧
      key out g.name.text = key m f.name.text ∧ Agreement f g := by
  obtain ⟨scope,env,eq⟩ := send
  cases Option.some.inj (eq.symm.trans read)
  obtain ⟨row,mem,form⟩ := member (scope := scope) (env := env) src
  obtain ⟨g,hit,shown,vis,same,grant⟩ := Transport.public_roundtrip ok mem
  have h := agreed form
  rw [h.name] at hit vis same
  exact ⟨g,hit,shown,vis,same,transfer h grant⟩

theorem Sent.origin (send : Sent logical m) (read : field? logical m.origin = some j)
    (ok : Interface.fromApi j = .ok out) (mem : Transport.Stored out g) :
    ∃ f ∈ exported m, Agreement f g := by
  obtain ⟨_,_,eq⟩ := send
  cases Option.some.inj (eq.symm.trans read)
  obtain ⟨f,seen,grant⟩ := Transport.original ok mem
  obtain ⟨src,hit,form⟩ := original seen
  exact ⟨src,hit,transfer (agreed form) grant⟩

theorem Sent.query (send : Sent logical m) (src : f ∈ exported m)
    (req : request = none ∨ request = some (qualified m f.name.text))
    (ok : callableSignatures m.package logical request = .ok result) :
    Reported result (qualified m f.name.text) (effects f) := by
  obtain ⟨scope,env,eq⟩ := send
  obtain ⟨g,mem,form⟩ := member (scope := scope) (env := env) src
  obtain ⟨name,_,bound⟩ := agreed form
  rw [←name] at req
  have read := Transport.query (m := view scope env m) eq mem req ok
  rw [name,bound] at read
  exact read

theorem Sent.direct (send : Sent logical out) (inc : Collection.Includes body u m) (close : Closed s m out)
    (mem : d ∈ u.declarations) (fn : d.value = .function f) (pub : d.isPublic) (ground : f.typeParameters = #[])
    (direct_ : ¬Collection.alias f) (req : request = none ∨ request = some (qualified out d.name.text))
    (ok : callableSignatures out.package logical request = .ok result) :
    Reported result (qualified out d.name.text) (Collection.names f) := by
  obtain ⟨r,_,_,grant⟩ := inc.public_member close mem fn pub ground direct_
  exact send.query grant req ok

theorem Sent.forwarded (send : Sent logical out) (inc : Collection.Includes body u m) (close : Closed s m out)
    (source : Collection.SourceAlias body u d) (req : request = none ∨ request = some (qualified out d.name.text))
    (ok : callableSignatures out.package logical request = .ok result) :
    ∃ owner n target, Below s (owner,n) (m,d.name.text) ∧ Known s owner ∧ owner.members[n]? = some target ∧
      target.public ∧ Reported result (qualified out d.name.text) (effects target) := by
  obtain ⟨f,listed,name,owner,n,target,path,known,leaf,visible,copy⟩ := inc.public_alias close source
  have grant := send.query listed (name.symm ▸ req) ok
  exact ⟨owner,n,target,path,known,leaf,visible,by simpa only [name,effects,copy] using grant⟩

end ViveProofs.Effects.Package.Emission
