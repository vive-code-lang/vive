-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Postorder.Closure
import Vive.Core.Native.HostABI.State
import Vive.Core.Result.Lists
import Vive.Core.Requirements.StructuralProof

/-! A successful group covers every store separately, while a failed
    group preserves the first diagnostic in argument order. -/
namespace ViveProofs.Cost.NativeLayout
open Vive.Core Vive.Core.Native
open Vive.Analysis Vive.Analysis.Reachable
open Native.HostABI

private theorem dispose_one (rs : List Record) (t : Ty) :
    (extendFromRoots [t] (ParamStep.children (Ty.dropStep rs)) {}).isOk = (t.dropParams rs).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [Ty.dropParams,Ty.collectParams_iff,←extendFromRoots_iff (cache := {}) (by simp [Closed])]
  cases extendFromRoots [t] (ParamStep.children (Ty.dropStep rs)) {} <;> simp [Except.isOk,Except.toBool]

private theorem layout_one (hit : reachableTypes graph roots = .ok all) (mem : ty ∈ roots) :
    ∃ part, reachableTypes graph [ty] = .ok part ∧ part ⊆ all := by
  unfold reachableTypes at hit ⊢
  obtain ⟨⟨ts,_⟩,ok,eq⟩ := Result.bind_ok hit
  cases eq
  obtain ⟨_,contains,closed⟩ := Postorder.inventory ok
  have seed : [ty] ⊆ ts := by simpa using (contains ty).mpr (.root mem)
  obtain ⟨out,_,ran⟩ := Postorder.admits.mpr ⟨ts,seed,closed⟩
  refine ⟨out,by rw [ran];rfl,?_⟩
  intro y h
  have reached := ((Postorder.inventory ran).2.1 y).mp h
  clear h
  induction reached with
  | root h => exact seed h
  | step _ step m ih =>
    obtain ⟨_,got,more⟩ := closed _ ih
    cases Except.ok.inj (got.symm.trans step)
    exact more m

/-- Persistent state retains its disposable control object on both exits
    and cannot store any borrowed part of the host call. -/
def checkState (graph : Checked) (entry : Proc) (s : Slot) (byValue : Bool) : Result Unit := do
  if byValue then throw "a state export requires the status ABI"
  let storage := s.ty.referent
  unless entry.liveOnExit true s && entry.liveOnExit false s && (storage.dropParams graph.records).isSome do
    throw "a state export must return its disposable storage on both ordinary exits"
  if (← reachableTypes graph [storage]).any Ty.isBorrowed then
    throw "persistent state cannot contain a call-scoped borrow"

private theorem singleton (graph : Checked) (entry : Proc) (s : Slot) (i : Nat) (v) :
    checkStates.group graph entry v [(s,i)] = checkState graph entry s v := by
  simp [checkStates.group,checkState,Proc.withExitMasks,Proc.withExitMask,withMembers,Proc.liveOnExit,
    dispose_one]

private theorem batch (hit : checkStates.group graph entry v states = .ok ()) (mem : (s,i) ∈ states) :
    checkState graph entry s v = .ok () := by
  unfold checkStates.group at hit
  cases v
  · let roots := states.map (·.1.ty.referent)
    let keep := states.all fun p => entry.liveOnExit true p.1 && entry.liveOnExit false p.1
    let drop := ParamStep.children (Ty.dropStep graph.records)
    change (do
      unless keep && (extendFromRoots roots drop {}).isOk do throw _
      if (← reachableTypes graph roots).any Ty.isBorrowed then throw _) = .ok () at hit
    split at hit
    · rename_i passed
      obtain ⟨retained,disposes⟩ := Bool.and_eq_true_iff.mp passed
      have held := List.all_eq_true.mp retained _ mem
      have seed : s.ty.referent ∈ roots := List.mem_map.mpr ⟨(s,i),mem,rfl⟩
      have disposable : (s.ty.referent.dropParams graph.records).isSome := by
        cases visit : extendFromRoots roots drop {} with
        | error _ => simp [visit,Except.isOk,Except.toBool] at disposes
        | ok set =>
          obtain ⟨closed,all⟩ := extendFromRoots_closed (by simp [Closed]) visit
          exact Ty.collectParams_iff.mpr (admits_iff_finite_solution.mpr ⟨set.toList, by simpa using all seed, closed⟩)
      obtain ⟨_,_,done⟩ := Result.bind_ok hit
      obtain ⟨xs,read,ok⟩ := Result.bind_ok done
      obtain ⟨part,ran,sub⟩ := layout_one read seed
      have clear : xs.any Ty.isBorrowed = false := by
        cases borrows : xs.any Ty.isBorrowed
        · rfl
        · simp [borrows] at ok
      have safe : part.any Ty.isBorrowed = false := List.any_eq_false.mpr (fun t m => List.any_eq_false.mp clear t (sub m))
      simp [checkState,held,disposable,ran,safe,bind,Except.bind,pure,Except.pure]
    · contradiction
  · contradiction

/-- State admission gives the same result and first diagnostic as
    checking each physical argument independently. -/
theorem checkStates_eq (graph : Checked) (entry : Proc) (states : List (Slot × Nat)) (byValue : Bool) :
    checkStates graph entry states byValue = states.forM fun (s,_) => checkState graph entry s byValue := by
  unfold checkStates
  split
  · rename_i accepted
    cases h : checkStates.group graph entry byValue states with
    | error why => simp [h,Except.isOk,Except.toBool] at accepted
    | ok u =>
      symm
      apply Result.forM_ok_iff.mpr
      exact fun (s,i) m => batch h m
  · congr 1
    funext slot
    exact singleton graph entry slot.1 slot.2 byValue

private def element? : Ty → Option Ty
  | .buf e => some e
  | _ => none

private theorem has_element (ss : List Ty) (e : Ty) :
    (ss.filterMap element?).elem e = ss.elem (.buf e) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.elem_iff,List.mem_filterMap]
  constructor
  · rintro ⟨t,mem,hit⟩
    unfold element? at hit
    split at hit <;> cases hit
    exact mem
  · exact fun m => ⟨_,m,rfl⟩

private theorem distinct_elements (ss seen : List Ty) :
    (List.eraseDups.loop ss seen).filterMap element? =
      List.eraseDups.loop (ss.filterMap element?) (seen.filterMap element?) := by
  induction ss generalizing seen with
  | nil => simp [List.eraseDups.loop,List.filterMap_reverse]
  | cons t ts ih =>
    rw [List.eraseDups.loop,List.filterMap_cons]
    cases el : element? t with
    | none =>
      split <;> simp [ih,el]
    | some e =>
      have eq : t = .buf e := by unfold element? at el; split at el <;> cases el; rfl
      subst t
      rw [List.eraseDups.loop,has_element]
      split <;> simp [ih,el]

/-- Host frame selection agrees with independent checks of the distinct
    buffer residents, in first occurrence order. -/
theorem bufferElements_eq (rs : List Record) (stores : List Ty) (exposed : Bool) :
    bufferElements rs stores exposed =
      (stores.filterMap fun | .buf e => some e | _ => none).eraseDups.filter
        (fun t => ObjectShape.plainElement rs t == exposed) := by
  unfold bufferElements
  dsimp only
  rw [(ObjectShape.plainQuery _ _).property]
  rfl

/-- Inline headers can equivalently deduplicate the stores first. -/
theorem bufferElements_public (rs : List Record) (stores : List Ty) :
    bufferElements rs stores true = stores.eraseDups.filterMap fun
      | .buf e => if ObjectShape.plainElement rs e then some e else none
      | _ => none := by
  have distinct : (stores.filterMap element?).eraseDups = stores.eraseDups.filterMap element? :=
    (distinct_elements stores []).symm
  rw [bufferElements_eq]
  change (stores.filterMap element?).eraseDups.filter _ = _
  rw [distinct,List.filter_filterMap]
  congr 1
  funext t
  unfold element?
  split <;> simp [Option.filter]

end ViveProofs.Cost.NativeLayout
