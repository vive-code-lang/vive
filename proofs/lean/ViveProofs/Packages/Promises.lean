-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Bounds
import ViveProofs.Packages.Promises.Slots
import ViveProofs.Packages.Promises.Successive

/-! VC-012/020. Use the public contract emitted for one version of a
    package as the manifest commitment of its replacement. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package
open Promises (Published)

variable {u v : Public} {expected actual : Json} {keys next : Keys}

def Upgrade (u : Public) (keys : Keys) (v : Public) (next : Keys) :=
  ∀ old, PublicMember u keys old → ∃ cur, PublicMember v next cur ∧
    cur.name = old.name ∧ Replaces old.worker old.shape cur.worker cur.shape

theorem replaces (l : Report u keys expected) (r : Report v next actual) :
    Contract expected actual ↔ Upgrade u keys v next := by
  constructor
  · rintro ⟨_,match_⟩ old pub
    obtain ⟨value,get,ok⟩ := match_ _ _ (l.member pub)
    obtain ⟨cur,public_,same,rfl⟩ := r.lookup.mp get
    exact ⟨cur,public_,same,replacement.mp ok⟩
  · intro upgrade
    refine ⟨fields l.valid,?_⟩
    intro name old row
    obtain ⟨m,pub,rfl,rfl⟩ := l.row.mp row
    obtain ⟨cur,published,same,cmp⟩ := upgrade _ pub
    exact ⟨_,r.lookup.mpr ⟨cur,published,same,rfl⟩,replacement.mpr cmp⟩

def required (expected : Json) : Keys := some (names expected)

/-- Admission with an earlier report succeeds exactly when each
    selected public spelling still offers a replacement contract. -/
theorem manifest (report : Promises.describe u keys = .ok expected) :
    Promises.check v expected = .ok () ↔
      ∃ actual, Report v (required expected) actual ∧ Upgrade u keys v (required expected) := by
  have prior := describe.mp report
  rw [check]
  constructor
  · rintro ⟨actual,got,cmp⟩
    have r := describe.mp got
    exact ⟨actual,r,(replaces prior r).mp cmp⟩
  · rintro ⟨actual,r,up⟩
    exact ⟨actual,describe.mpr r,(replaces prior r).mpr up⟩

/-- A public alias may change its defining worker while keeping
    the earlier contract, including both exits and permissions. -/
theorem updated_member (report : Promises.describe u keys = .ok expected)
    (ok : Promises.check v expected = .ok ()) (member : PublicMember u keys old) :
    ∃ cur ∈ v, cur.name = old.name ∧ (∀ g ∈ v, g.name = old.name → g = cur) ∧
      let m := old.worker
      let n := cur.worker
      Frame.Exits (clientSignature m.signature) (clientSignature n.signature) ∧
      n.abi.grants ⊆ m.abi.grants ∧ n.abi.byteBankWrites ⊆ m.abi.byteBankWrites ∧ m.abi.readOnly ⊆ n.abi.readOnly ∧
      (∀ i plain, Granted m.abi.ownerReads i plain → Granted n.abi.ownerReads i plain) ∧
      (m.withoutRefusal → n.withoutRefusal) ∧ (m.mayFault = false → n.mayFault = false) ∧
      (m.workerSafe → n.workerSafe) ∧ (m.abi.isolated → n.abi.isolated) ∧
      (m.signature.deadlockFree → n.signature.deadlockFree) := by
  obtain ⟨_,r,up⟩ := (manifest report).mp ok
  obtain ⟨cur,published,same,p⟩ := up old member
  have one (g) (hit : g ∈ v) (key : g.name = old.name) : g = cur := by
    have eq := key.trans same.symm
    exact r.distinct ⟨hit,eq.symm ▸ published.2⟩ published eq
  exact ⟨cur,published.1,same,one,Frame.update p,p.trust,p.banks,p.readOnly,grants.mp p.owners,p.noRefusal,p.faultFree,
    p.workerSafe,p.isolated,p.deadlockFree⟩

end ViveProofs.Packages.Contracts
