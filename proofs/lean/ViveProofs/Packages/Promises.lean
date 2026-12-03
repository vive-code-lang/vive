-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Bounds
import ViveProofs.Packages.Promises.Slots
import ViveProofs.Packages.Promises.Successive

/-! VC-012/020. Use the public contract emitted for one version of a
    package as the manifest commitment of its replacement. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Vive.Surface.Package (SourceScheme)

variable {u v : Public} {left right expected actual : Json} {keys next : Keys} {ms ns : Modules}

structure Upgrade (u : Public) (keys : Keys) (ms : Modules) (v : Public) (next : Keys) (ns : Modules) : Prop where
  members : ∀ old, PublicMember u keys old →
    ∃ cur, PublicMember v next cur ∧ nameOf cur = nameOf old ∧ Replaces old (layout u keys ms old) cur (layout v next ns cur)
  schemes : ∀ name old, Revealed keys ms name old →
    ∃ cur, Revealed next ns name cur ∧ Compatible old cur

theorem replaces (l : Report u left keys ms expected) (r : Report v right next ns actual) :
    Contract expected actual ↔ Upgrade u keys ms v next ns := by
  constructor
  · rintro ⟨_,match_⟩
    constructor
    · intro old pub
      obtain ⟨value,get,ok⟩ := match_ _ _ (l.member pub)
      rcases r.lookup.mp get with ⟨cur,public_,same,rfl⟩|⟨s,_,rfl⟩
      · exact ⟨cur,public_,same,replacement.mp ok⟩
      · exact (member_only ok).elim
    · intro name old pub
      obtain ⟨value,get,ok⟩ := match_ _ _ (l.scheme pub)
      rcases r.lookup.mp get with ⟨cur,_,_,rfl⟩|⟨s,public_,rfl⟩
      · exact (numeric_only ok).elim
      · exact ⟨s,public_,compatibility.mp ok⟩
  · intro pass
    refine ⟨fields l.valid,?_⟩
    intro name old row
    rcases l.row.mp row with ⟨m,pub,rfl,rfl⟩|⟨s,pub,rfl⟩
    · obtain ⟨cur,published,same,cmp⟩ := pass.members _ pub
      exact ⟨_,r.lookup.mpr (.inl ⟨cur,published,same,rfl⟩),replacement.mpr cmp⟩
    · obtain ⟨cur,published,cmp⟩ := pass.schemes _ _ pub
      exact ⟨_,r.lookup.mpr (.inr ⟨cur,published,rfl⟩),compatibility.mpr cmp⟩

def required (expected : Json) : Keys := some (names expected)

theorem applies (l : Report u left keys ms expected) :
    Promises.check v right expected = .ok () ↔
      ∃ ns actual, Report v right (required expected) ns actual ∧ Upgrade u keys ms v (required expected) ns := by
  rw [check]
  constructor
  · rintro ⟨actual,got,cmp⟩
    obtain ⟨ns,r⟩ := describe.mp got
    exact ⟨ns,actual,r,(replaces l r).mp cmp⟩
  · rintro ⟨ns,actual,r,up⟩
    exact ⟨actual,describe.mpr ⟨ns,r⟩,(replaces l r).mpr up⟩

/-- The old report may describe every export or a requested selection.
    Admission with that commitment succeeds exactly when the selected
    declarations are available and their typed offers refine the old
    ones. The binding kind and qualified public name persist. -/
theorem manifest (report : Promises.describe u left keys = .ok expected) :
    Promises.check v right expected = .ok () ↔
      ∃ ms ns actual, Report u left keys ms expected ∧ Report v right (required expected) ns actual ∧
        Upgrade u keys ms v (required expected) ns := by
  constructor
  · intro accepted
    obtain ⟨ms,l⟩ := describe.mp report
    obtain ⟨ns,actual,r,up⟩ := (applies l).mp accepted
    exact ⟨ms,ns,actual,l,r,up⟩
  · rintro ⟨ms,ns,actual,l,r,up⟩
    exact (applies l).mpr ⟨ns,actual,r,up⟩

/-- Procedure lookup and permission directions through two actual
    package contract queries, including partially selected reports. -/
theorem updated_member (report : Promises.describe u left keys = .ok expected)
    (ok : Promises.check v right expected = .ok ()) (member : PublicMember u keys m) :
    ∃ n ∈ v.members, n.signature.isPrivate = false ∧ nameOf n = nameOf m ∧
      (∀ g ∈ v.members, g.signature.isPrivate = false → nameOf g = nameOf m → g = n) ∧
      Frame.Exits (clientSignature m.signature) (clientSignature n.signature) ∧
      n.abi.grants ⊆ m.abi.grants ∧ n.abi.byteBankWrites ⊆ m.abi.byteBankWrites ∧ m.abi.readOnly ⊆ n.abi.readOnly ∧
      (m.withoutRefusal → n.withoutRefusal) ∧ (m.mayFault = false → n.mayFault = false) ∧
      (m.workerSafe → n.workerSafe) ∧ (m.abi.isolated → n.abi.isolated) ∧
      (m.signature.deadlockFree → n.signature.deadlockFree) := by
  obtain ⟨_,_,_,_,cur,match_⟩ := (manifest report).mp ok
  obtain ⟨n,published,same,p⟩ := match_.members m member
  have one (g) (hit : g ∈ v.members) (pub : g.signature.isPrivate = false) (key : nameOf g = nameOf m) : g = n := by
    have eq := key.trans same.symm
    exact cur.distinct ⟨hit,pub,eq.symm ▸ published.2.2⟩ published eq
  exact ⟨n,published.1,published.2.1,same,one,Frame.update p,p.trust,p.banks,p.readOnly,p.noRefusal,p.faultFree,p.workerSafe,
    p.isolated,p.deadlockFree⟩

theorem updated_scheme (r : Report u left keys ms expected) (ok : Promises.check v right expected = .ok ())
    (pub : Revealed keys ms name old) :
    ∃ key api m n cur, (key,api) ∈ Wire.Object.rows right ∧ Vive.Surface.Package.Interface.fromApi api = .ok m ∧
      m.schemes[n]? = some cur ∧ name = m.name ++ "." ++ n ∧ Widens old.requirements cur.requirements := by
  obtain ⟨_,_,new,match_⟩ := (applies r).mp ok
  obtain ⟨cur,published,cmp⟩ := match_.schemes _ _ pub
  obtain ⟨key,api,m,n,found,read,hit,same,_⟩ := new.surface published
  exact ⟨key,api,m,n,cur,found,read,hit,same,widens cmp.2⟩

end ViveProofs.Packages.Contracts
