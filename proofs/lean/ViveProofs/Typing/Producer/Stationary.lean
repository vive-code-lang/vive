-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement.Scope
import Vive.Core.Check.Flow.Retirement.Productive
import ViveProofs.Typing.Producer.Unrooted

/-! The source and published graph agree on which formal slots
    retain window parents. Retirement is an identity when an
    instruction ends no loan or when there are no such formals. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing

private theorem filtered (xs : List α) (f : α → Bool) (test : Nat → Bool)
    (ok : ∀ pair ∈ xs.zipIdx, f pair.1 = test pair.2) :
    (xs.zipIdx.filterMap fun (arg,i) => if f arg then some i else none) = (List.range xs.length).filter test := by
  have aux (ys : List (α × Nat)) (same : ∀ pair ∈ ys, f pair.1 = test pair.2) :
      (ys.filterMap fun (arg,i) => if f arg then some i else none) = (ys.map Prod.snd).filter test := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.forall_mem_cons] at same
      obtain ⟨arg,i⟩ := y
      simp only [List.filterMap_cons,List.map_cons,List.filter_cons,same.1]
      cases test i <;> simp [ih same.2]
  rw [aux _ ok]
  simp [List.range_eq_range']

theorem Issued.outgoing (made : Issued q c t) : c.returnedWindows = returnedWindows (env p q.decl plan) := by
  unfold returnedWindows
  change _ = (List.range q.decl.args.length).filter _
  rw [←made.args]
  have same (i : Nat) :
      ((c.scope.slot i).ty.isWindow && (c.scope.slot i).origins.isSome) =
      (((env p q.decl plan).ty i).isWindow && ((env p q.decl plan).slot i).origins.isSome) := by
    rw [made.ty,made.origins]
  obtain ⟨_,d,_,_,_,rfl⟩ := made.recorded.trace.configured
  apply filtered d.args (fun arg => arg.ty.isWindow && arg.origins.isSome)
  rintro ⟨arg,i⟩ mem
  have slot := List.mem_zipIdx_iff_getElem?.mp mem
  have eq := same i
  change (d.slots.toArray[i]!.ty.isWindow && d.slots.toArray[i]!.origins.isSome) = _ at eq
  have inside := (List.getElem?_eq_some_iff.mp slot).choose
  have at_ : d.slots.toArray[i]! = arg := by simp [Proc.slots,getElem!_def,List.getElem?_append_left inside,slot]
  rwa [at_] at eq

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

theorem Issued.retirable {r : ReadMap} {row : Check.Flow.Payload}
    (sent : Issued q c t) (observed : Check.Flow.Retirement.Observed c pc op y n row) :
    Retirable (env p q.decl plan) row.live (r.operation op) := by
  right
  rw [endingSlots_map,←sent.outgoing]
  exact Check.Flow.Retirement.productive sent.recorded.trace.configured observed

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
