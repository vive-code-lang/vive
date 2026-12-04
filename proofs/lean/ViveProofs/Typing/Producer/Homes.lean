-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Availability.Projection
import ViveProofs.Typing.Producer.Places

/-! Each changed operand has a live reaching definition. A selected
    value read also keeps the physical and exclusive permissions
    established by the source walk. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow (Inspection)
open Allocated (ticket Ready)

structure Remapping (c : Check.Flow.Config) (g : Env) (pc : Nat) (f : Frame) (op : Op) (raw : Op) (r : ReadMap) : Prop where
  selected : r.operation raw = op
  slots : Ready f r.slot
  words : Ready f r.word
  bounds : Allocated.Coordinates c.scope g raw r
  tickets : ticket op → r.slot = id
  separates : Inspection c pc f raw → Separates g f op

theorem FormedBody.projection (ok : FormedBody p q plan) (made : Issued q c t) (links : Links p q c)
    (facts : Vacancies.PrincipalFacts (env p q.decl plan) q.code values)
    (active : t pc = some row) (fetch : q.code[pc]? = some (.step op y n)) :
    ∃ raw r, c.code[pc]? = some (.step raw y n) ∧ Remapping c (env p q.decl plan) pc (retire (env p q.decl plan) row.live op) op raw r := by
  obtain ⟨raw,r,found,eq,_,slots,words,fixed⟩ := ViveProofs.Optimization.Naming.Availability.projection made links facts ok active fetch
  subst op
  have formed := (ok.closed made links facts).1 pc row active
  have legal := (ok.ready formed fetch).formed formed.legal
  exact ⟨raw,r,found,rfl,slots,words,Allocated.coordinates made found fetch,fixed,made.separates links found fetch legal⟩

end ViveProofs.Typing.Producer
