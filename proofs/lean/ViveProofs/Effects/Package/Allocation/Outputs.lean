-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Inputs
import Vive.Surface.Package.ABI

/-! A result appends its output vectors to the input slots.
    Reusing a logical split output emits its physical slots once. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Package (ABI)
open Vive.Surface.Package.Plan (ResultSlots Arguments Both)

def Extended (s : Slots) (r : ResultSlots) := Added s r.slots r.outputs.toList

theorem ordinary (e t s) : Extended s (Package.Plan.single e t s) := (result s (Layout.carriers e t)).added

theorem acquired (ok : Package.Plan.acquire env args ty symbol site role = .ok out) : Extended args.slots out := by
  unfold Package.Plan.acquire at ok
  dsimp only at ok
  split at ok <;> try contradiction
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases ok
  exact added _ _ _

open Vive.Surface.Package.Plan (allocate reusable Lane outputLane reserveOutput)

private theorem extended (h : Extended s r) (name carrier) : Extended s (allocate r name carrier).1 := by
  let f : Vive.Source.Formal := ⟨name,some carrier,false,.place,none⟩
  have more := h.then_ (added r.slots f false)
  change Added s (r.slots.add f).1 (r.outputs.push (r.slots.add f).2).toList
  simpa using more

private theorem lane_kept {p : Both × Array Lane} (h : Extended s p.1.result) : Extended s (outputLane fs owner carrier ty p i).1.result := by
  obtain ⟨both,live⟩ := p
  unfold outputLane
  dsimp only
  cases reusable both fs (lane owner i) ty
  · exact extended h _ _
  · exact h

theorem allocated_output {p : Both} (h : Extended s p.result) : Extended s (reserveOutput e fs p name t).1.result := by
  let step := outputLane fs name (Layout.carrier e t) t
  have all (xs : List Nat) (before : Both × Array Lane) (old : Extended s before.1.result) :
      Extended s (xs.foldl step before).1.result := by
    induction xs generalizing before with
    | nil => exact old
    | cons _ _ ih => exact ih _ (lane_kept old)
  change Extended s ((Array.range _).foldl step (p,#[])).1.result
  rw [←Array.foldl_toList]
  exact all _ _ h

private theorem pushed (ok : Package.Plan.slot e site fs p n = .ok q) (prior : Extended s p.1.result) :
    Extended s q.1.result := by
  obtain ⟨plan,live⟩ := p
  unfold Package.Plan.slot at ok
  dsimp only at ok
  cases hit : fs[n.text]? <;> rw [hit] at ok
  next => cases ok
  next t =>
    dsimp only at ok
    cases assigned : plan.assigned[n.text]? <;> rw [assigned] at ok
    next =>
      cases ok
      exact allocated_output prior
    next prev =>
      dsimp only at ok
      split at ok <;> cases ok
      exact prior

private theorem outputs (live : Array Token) (ok : live.foldlM (Package.Plan.slot e site fs) p = .ok q)
    (prior : Extended s p.1.result) : Extended s q.1.result := by
  rw [←Array.foldlM_toList] at ok
  generalize live.toList = xs at ok
  induction xs generalizing p with
  | nil => cases ok; exact prior
  | cons _ _ ih =>
    obtain ⟨_,one,rest⟩ := bind_ok ok
    exact ih (pushed one prior) rest

theorem branch (ok : Package.Plan.branch e site exits arms p edge = .ok q) (prior : Extended s p.result) :
    Extended s q.result := by
  unfold Package.Plan.branch at ok
  cases found : exits.find? (·.edge.text == edge) <;> rw [found] at ok
  · cases ok
  rename_i exit_
  dsimp only at ok
  cases choice : arms.find? (·.tag == exit_.tag.text) <;> rw [choice] at ok
  · cases ok
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [pure_bind] at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨⟨plan,names⟩,read,ok⟩ := bind_ok ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := bind_ok ok
  cases ok
  exact outputs _ read prior

theorem split_slots (ok : Package.Plan.split e ty site exits s = .ok out) : Extended s out := by
  unfold Package.Plan.split at ok
  dsimp only at ok
  split at ok <;> try contradiction
  simp only [pure_bind] at ok
  obtain ⟨_,yes,ok⟩ := bind_ok ok
  obtain ⟨_,no,ok⟩ := bind_ok ok
  cases ok
  exact branch no (branch yes (Added.refl s))

theorem results (ok : Package.Plan.results e ty f symbol site args = .ok out) : Extended args.slots out := by
  unfold Package.Plan.results at ok
  split at ok
  · exact acquired ok
  · split at ok
    · cases ok
      exact ordinary ..
    · exact split_slots ok

structure Physical (abi : ABI) : Prop where
  slots : ∃ fs : List Vive.Source.Formal, abi.layout.frame.entry = fs.map .slot ∧
    fs.map (·.name) = flatten abi.layout.inputs ++ abi.layout.outputs.toList
  unique : (flatten abi.layout.inputs ++ abi.layout.outputs.toList).Nodup

theorem assembled (args : Listed a) (extends_ : Extended a.slots r) :
    Physical (Package.Plan.assemble f name site a r) := by
  have names := extends_.names.trans (congrArg (· ++ r.outputs.toList) args.2)
  have once := (extends_.valid args.1).once
  rw [names] at once
  exact ⟨⟨_,rfl,names⟩,once⟩

/-- Every successful package ABI lists its unique formal names in
    input-group order followed by the fresh outputs. -/
theorem member (ok : Package.memberABI e m f = .ok abi) : Physical abi := by
  obtain ⟨_,result_,eq⟩ := bind_ok ok
  cases eq
  exact assembled (listed_arguments ..) (results result_)

end ViveProofs.Effects.Package.Allocation
