-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Gather
import Vive.Core.Native.ObjectC.Partition.State
import Vive.Core.Native.ObjectC.Group.Preserve

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open ObjectC.Machine (Match Store Cells)
variable {p : Checked} {u : C.TranslationUnit} {f g : Member p u} {site : C.Objects.Group.Invocation} {req : ObjectC.Machine.Requirements} {xs : List Nat} {ws : List CallWindow}
variable (e : Edge f g req site xs ws y n) {s t : Slots} {c out : Cells} {i : Nat}

private def puts (i : Nat) (row : Native.Argument × Nat) := row.1.slot == i && row.1.writes

private theorem source (bound : i < s.size) :
    (Transfers.leave s t e.plan)[i]? =
      some (match e.plan.zipIdx.find? (puts i) with | none => s[i] | some (_,j) => t[j]!) := by
  rw [Transfers.leave,Array.getElem?_ofFn]
  simp only [dif_pos bound]
  unfold puts
  cases e.plan.zipIdx.find? _ <;> rfl

private theorem target (bound : i < c.size) :
    (C.Objects.Group.restore c out (e.destinations))[i]? =
      some (match e.plan.zipIdx.find? (puts i) with | none => c[i] | some (_,j) => out[j]!.map C.Objects.Machine.lower) := by
  rw [C.Objects.Group.restore,Array.getElem?_ofFn]
  simp only [dif_pos bound,Edge.destinations,List.zipIdx_map,List.find?_map]
  change some (match (e.plan.zipIdx.find? (puts i)).map (Prod.map (route (f.scope req)) id) with
    | some (_,j) => out[j]!.map C.Objects.Machine.lower | none => c[i]) = _
  cases e.plan.zipIdx.find? (puts i) <;> rfl

theorem regain (input : prepareCall s xs ws = .ok (some (Transfers.enter s e.plan,parents)))
    (retained : Transfers.Holds (Transfers.demands xs e.plan) (Transfers.enter s e.plan) t)
    (caller : Match (f.scope req) base m s c) (callee : Match (g.scope req) base m t out) :
    Match (f.scope req) base m (restoreArgs (moveArgs s xs) xs (restoreParents parents t))
      (C.Objects.Group.restore c out (e.destinations)) := by
  rw [←e.input.leave input retained]
  refine ⟨by simp [Transfers.leave,caller.width],by simp [C.Objects.Group.restore,caller.size],caller.fits,?_⟩
  intro i v visible hit
  have bound : i < s.size := by simpa [Transfers.leave] using (Array.getElem?_eq_some_iff.mp hit).1
  have lim : i < c.size := by rwa [caller.size]
  rw [source e bound] at hit
  rw [target e lim]
  cases put : e.plan.zipIdx.find? (puts i) <;> simp only [put,Option.some.injEq] at hit ⊢
  case none =>
    obtain ⟨x,got,same⟩ := caller.has visible (by rw [getElem?_pos s i bound,hit])
    exact ⟨x,by simpa [lim] using got,same⟩
  case some pair =>
    obtain ⟨a,j⟩ := pair
    have focus := List.find?_some put
    change (a.slot == i && a.writes) = true at focus
    have dest : a.slot = i := eq_of_beq (Bool.and_eq_true_iff.mp focus).1
    have pos := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some put)
    rw [CallInventory.value_eq_join] at hit
    have j_ : j < (g.scope req).vars.length := by
      have at_ := (List.getElem?_eq_some_iff.mp pos).1
      rw [e.size] at at_
      change j < (g.worker.worker.params ++ g.worker.worker.locals).length
      simp only [List.length_append]; omega
    obtain ⟨x,got,same⟩ := callee.has j_ (Option.join_eq_some.mp hit)
    refine ⟨C.Objects.Machine.lower x,by simp [getElem!_def,got],?_⟩
    have k := (e.fit pos).1
    rw [dest] at k
    rw [k]; exact ObjectC.Locals.typed (·-1) same

private theorem silent (safe : available (f.scope req) pins e.plan (g.scope req) g.anchors) (slot : i ∈ pins) :
    e.plan.zipIdx.find? (puts i) = none := by
  apply List.find?_eq_none.mpr
  rintro ⟨a,j⟩ h hit
  have eq : a.slot = i ∧ a.writes := by simpa [puts] using hit
  exact (safe a (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)) eq.2).1 (eq.1.symm ▸ slot)

private theorem preserve (safe : available (f.scope req) pins e.plan (g.scope req) g.anchors) :
    ObjectC.Locals.keeps c (C.Objects.Group.restore c out (e.destinations)) pins := by
  intro i h
  by_cases in_ : i < c.size
  · rw [target e in_,silent e safe h,getElem?_pos c i in_]
  · rw [C.Objects.Group.restore,Array.getElem?_ofFn,dif_neg in_,getElem?_neg c i in_]

/-- When the child returns, the homes pointed into by the caller
    are intact. Every needed pointer written back has an owner already
    protected by the suspended caller. -/
theorem regainPointers (old : Held upper f.anchors pc (f.scope req) c outer)
    (child : ObjectC.Locals.Frozen (sent g.anchors e.destinations) (needs g.anchors ret) (g.scope req) out (c::outer) (guards g.anchors ret)) (ok : e.permits pc)
    (point : g.proc.code[ret]? = some (.ret flag)) :
    Held upper f.anchors (if flag then y else n) (f.scope req) (C.Objects.Group.restore c out (e.destinations)) outer := by
  suffices row : ∀ i p, (C.Objects.Group.restore c out e.destinations)[i]?.join = some (.loan p) →
      ((f.scope req).kind i).points ∧ (needs f.anchors (if flag then y else n) i →
        ObjectC.Locals.Bound upper (f.scope req) (C.Objects.Group.restore c out e.destinations) outer
          (guards f.anchors (if flag then y else n)) p ∧ (p.depth = 0 → allows f.anchors i p.slot)) from
    ⟨fun i p hit => ⟨(row i p hit).1,fun rd => ((row i p hit).2 rd).1⟩,fun i p hit rd => ((row i p hit).2 rd).2⟩
  intro i p present
  have keep := ok.2.1 flag i
  have bound := (Array.getElem?_eq_some_iff.mp (Option.join_eq_some.mp present)).1
  simp only [C.Objects.Group.restore,Array.size_ofFn] at bound
  rw [target e bound] at present
  cases find : e.plan.zipIdx.find? (puts i) with
  | none =>
    have prev : c[i]?.join = some (.loan p) := by simpa [find,bound] using present
    obtain ⟨ty,loc⟩ := old.1 _ _ prev
    refine ⟨ty,fun live => ?_⟩
    obtain ⟨sub,need⟩ := keep live
    have miss : ¬e.grants flag i := by
      intro take
      obtain ⟨a,mem,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp take).2
      obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp mem
      exact List.find?_eq_none.mp find (a,j) (List.mem_zipIdx_iff_getElem?.mpr h) hit
    have prior := need.resolve_right miss
    exact regained (focusBound (loc prior) (old.2 _ _ prev prior)) sub (preserve e ok.1)
  | some pair =>
    obtain ⟨a,j⟩ := pair
    have loc : e.plan[j]? = some a := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some find)
    have dest : a.slot = i ∧ a.writes := by simpa [puts] using List.find?_some find
    have changed : out[j]!.map C.Objects.Machine.lower = some (.loan p) := by simpa [find] using present
    obtain ⟨ptr,typed,rfl⟩ := ObjectC.Locals.lowered changed
    obtain ⟨ty,root⟩ := child _ _ typed
    rw [←(e.fit loc).1] at ty
    refine ⟨dest.1 ▸ ty,fun live => ?_⟩
    have sources := (ok.1 a (List.mem_of_getElem? loc) dest.2).2 ty
    have external : ∀ i ∈ guards g.anchors ret, ((g.scope req).kind i).points := by
      cases at_ : g.anchors.homes[ret]? with
      | none => simp [guards,at_]
      | some homes =>
        have row := Array.all_eq_true_iff_forall_mem.mp sources homes (Array.mem_of_getElem? at_)
        simpa [guards,at_,pointer,List.all_eq_true] using row
    have rights := (ok.2.2.2 (a,j) (List.mem_of_find?_eq_some find) ty).2 dest.2
    have parent : ObjectC.Locals.Frozen upper (sent g.anchors e.destinations) (f.scope req) c outer
        (focus f.anchors i (guards f.anchors pc)) := by
      intro k p at_
      obtain ⟨typed,place⟩ := old.1 k p at_
      refine ⟨typed,fun h => ?_⟩
      obtain ⟨j,b,read,pos,rfl⟩ := (sent_arg e).mp h
      have active := (ok.2.2.2 (b,j) (List.mem_zipIdx_iff_getElem?.mpr pos) typed).1 read
      have sub := dest.1 ▸ rights.1 b (List.mem_of_getElem? pos) active
      exact (focusBound (place active) (old.2 _ _ at_ active)).retain sub (fun _ _ => rfl)
    have exit_ : (flag,ret) ∈ exits g.proc.code := by
      apply List.mem_filterMap.mpr
      exact ⟨(.ret flag,ret),List.mem_zipIdx_iff_getElem?.mpr (by simpa using point),rfl⟩
    have required := rights.2 _ exit_ (dest.1.symm ▸ live)
    exact regained ((root required).returned parent external (fun _ h _ => h)) (keep live).1 (preserve e ok.1)

open ObjectC.Partition (Ready phase)

theorem regainFields (input : prepareCall s xs ws = .ok (some (Transfers.enter s e.plan,parents)))
    (retained : Transfers.Holds (Transfers.demands xs e.plan) (Transfers.enter s e.plan) t)
    (caller : Match (f.scope req) base m s c) (old : Ready (f.scope req) (phase f.aliases pc) s c)
    (permit : e.permits pc) (flag : Bool) :
    Ready (f.scope req) (phase f.aliases (if flag then y else n))
      (restoreArgs (moveArgs s xs) xs (restoreParents parents t)) out := by
  obtain ⟨init,next⟩ := permit.2.2.1
  rw [init] at old
  rw [next,←e.input.leave input retained]
  refine ⟨?_,by simp⟩
  intro i hi hi_
  obtain ⟨lower,upper⟩ := ObjectC.Partition.inSuffix.mp hi
  rw [←caller.width] at upper
  have none_ : e.plan.zipIdx.find? (puts i) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨a,j⟩ mem writes
    have lim : a.slot < (f.scope req).vars.length := (e.fit (List.mem_zipIdx_iff_getElem?.mp mem)).2.1
    have eq : a.slot = i := eq_of_beq (Bool.and_eq_true_iff.mp writes).1
    omega
  rw [source e upper,none_,←getElem?_pos s i upper]
  exact old.1 i hi hi_

end ViveProofs.Renderer.Objects.Group
