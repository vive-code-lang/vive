-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement.Scope
import Vive.Core.Check.Flow.Retirement.Productive
import ViveProofs.Typing.Producer.Cleanup
import ViveProofs.Typing.Producer.Unrooted

/-! The source and published graph agree on which slots
    retain window parents. Retirement is an identity when an
    instruction ends no loan or when there are no such slots. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

theorem Issued.outgoing (made : Issued q c t) : c.returnedWindows = returnedWindows (env p q.decl plan) := by
  unfold returnedWindows
  rw [made.length]
  have same (i : Nat) :
      ((c.scope.slot i).ty.isWindow && (c.scope.slot i).origins.isSome) =
      (((env p q.decl plan).ty i).isWindow && ((env p q.decl plan).slot i).origins.isSome) := by
    rw [made.ty,made.origins]
  obtain ⟨_,d,_,_,_,rfl⟩ := made.recorded.trace.configured
  change Check.Flow.namedWindows d.slots.toArray = (List.range d.slots.length).filter _
  rw [Check.Flow.namedWindows_eq,List.size_toArray]
  exact congrArg (fun test => (List.range d.slots.length).filter test) (funext same)

def ending : Op → Bool
  | .drop .. | .endLoans .. => true
  | _ => false

def Stationary (d : Proc) (op : Op) := ending op = false ∨ returnedWindows (env default d {}) = []

instance : Decidable (Stationary d op) := by unfold Stationary; infer_instance

open Check.Flow.Retirement (Ready)

theorem endingSlots_map (r : ReadMap) (op : Op) : endingSlots (r.operation op) = endingSlots op := by
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl
  simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id,ReadMap.operand,endingSlots]
  exact List.map_id _

theorem Stationary.ready (h : Stationary d op) : Ready (env p d plan) f op := by
  rcases h with notEnding | noWindows
  · have none_ : endingSlots op = [] := by
      unfold ending at notEnding
      split at notEnding <;> first | contradiction | simp [endingSlots, *]
    intro i _ active
    simp [Check.Flow.Retirement.Active,WindowOrigins.active,none_] at active
  change returnedWindows (env p d plan) = [] at noWindows
  simp [Ready,noWindows]

theorem Issued.retired {r : ReadMap} {row : Check.Flow.Payload}
    (sent : Issued q c t) (observed : Check.Flow.Retirement.Observed c pc op y n row) :
    (Check.Flow.promote c (.step op y n) row).live = retire (env p q.decl plan) row.live (r.operation op) := by
  let g := env p q.decl plan
  have eq : (Check.Flow.promote c (.step op y n) row).live =
      Check.Flow.Retirement.image (Check.Flow.retireWindows c.returnedWindows row.live op) := by
    unfold Check.Flow.promote
    dsimp only
    split <;> rename_i hit <;> rw [hit] <;> rfl
  have productive := Check.Flow.Retirement.productive sent.recorded.trace.configured observed
  rw [sent.outgoing (p:=p) (plan:=plan)] at productive
  rw [eq,sent.outgoing (p:=p) (plan:=plan),Check.Flow.Retirement.agree g _ _ productive]
  simp only [retire,endingSlots_map]
  rfl

theorem Issued.retirable {r : ReadMap} {row : Check.Flow.Payload}
    (sent : Issued q c t) (observed : Check.Flow.Retirement.Observed c pc op y n row) :
    Retirable (env p q.decl plan) row.live (r.operation op) := by
  right
  rw [endingSlots_map,←sent.outgoing]
  refine ⟨Check.Flow.Retirement.productive sent.recorded.trace.configured observed,?_⟩
  have name (i) : (ValueInputs.workingNames q.decl)[i]! = (c.scope.slot i).name := by
    rw [ValueInputs.workingNames_eq,←sent.names,scope_slot sent.recorded.trace.configured]
    cases hit : c.scope.decl.slots[i]? <;> simp [Check.names,getElem!_def,hit] <;> rfl
  rw [show (env p q.decl plan).caller = q.decl from rfl, funext name,
    funext (sent.origins (p := p) (plan := plan)), ←sent.retired observed]
  exact Check.Flow.Retirement.anchors observed

theorem Stationary.retired (h : Stationary d op) : retire (env p d plan) f op = f := by
  rcases h with no | none_
  · unfold ending at no
    split at no <;> first | contradiction | simp [retire,endingSlots, *]
  change returnedWindows (env p d plan) = [] at none_
  simp [retire,none_]

theorem ending_map (r : ReadMap) (op : Op) : ending (r.operation op) = ending op := by
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl

theorem Stationary.promoted {r : ReadMap} (h : Stationary q.decl (r.operation op)) (made : Issued q c t) :
    Check.Flow.promote c (.step op y n) row = row := by
  rcases h with no | none_
  · rw [ending_map] at no
    unfold ending at no
    split at no <;> first | contradiction | simp [Check.Flow.promote,Check.Flow.retireWindows,Id.run, *]
  have absent : c.returnedWindows = [] := (made.outgoing (p:=default) (plan:={})).trans none_
  simp [Check.Flow.promote,Check.Flow.retireWindows,absent,Id.run,pure]

theorem Unrooted.stationary (h : Unrooted d) : Stationary d op :=
  Or.inr (by simp [returnedWindows,h.slot])

end ViveProofs.Typing.Producer
