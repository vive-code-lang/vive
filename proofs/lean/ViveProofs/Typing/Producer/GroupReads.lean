-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.ParentLiveness
import ViveProofs.Typing.Producer.Scopes

/-! Construction and extraction duties follow from the published
    declarations and the live parent descriptors at each visited frame. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow.Product (composite)
open Check.Flow.AccessFacts (Guarded)

def positionPermit (g : Env) (op : Op) := decide (CalleeSignature g op ∧ NoScopedCopies g op)

def PositionPermissions (g : Env) (code : Array Instr) :=
  Protects g ∧ Every code (positionPermit g)

instance : Decidable (PositionPermissions g code) := by unfold PositionPermissions Protects; infer_instance

theorem NoPlaces.descriptors (flat : NoPlaces g) : DescriptorHomes g :=
  fun _ _ _ _ j _ => flat.unplaced j

theorem FormedBody.group_reads (ok : FormedBody p q plan) (made : Issued q c t) (links : Links p q c)
    (best : Vacancies.PrincipalFacts (env p q.decl plan) q.code facts) (hit : t pc = some row)
    (fetch : q.code[pc]? = some (.step op y n)) (named : ¬Unrooted q.decl) (one : composite op)
    (flat : NoPlaces (env p q.decl plan)) (secure : Protects (env p q.decl plan))
    (operands_ : PositionOperands (env p q.decl plan) q.code)
    (guards : Guarded (env p q.decl plan) op) (sep : Separates (env p q.decl plan) row.live op)
    (ran : Check.transfer c.scope pc (SlotState.hasLoan row.live) row.live op = .ok out) :
    Reads (env p q.decl plan) row.live op := by
  obtain ⟨declarations,types⟩ := ok.aggregate fetch named one
  have schema := links.schema declarations
  have matched := made.aggregates (plan:=plan) ok.1.1 links.records
  have seen := ok.positioned made links best ⟨schema.signature,rfl,declarations.2,secure⟩ flat.descriptors operands_ hit
  obtain ⟨_,_,legal⟩ := (ok.closed made links best).1 _ _ hit
  apply matched.reads schema links.roles (made.unplaced flat) (made.reuse legal) legal.1 one types _ guards sep ran
  exact matched.duties schema (made.reuse legal) secure seen one types ran

end ViveProofs.Typing.Producer
