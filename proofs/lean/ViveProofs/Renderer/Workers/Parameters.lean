-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Workers

/-! Bind a scalar worker to automatic storage at a call site. Each
    declared object occupies one distinct position in the private store.
    Only the parameter prefix of the logical frame supplies live data. -/
namespace ViveProofs.Renderer.Workers
open Vive.Core Native Reference
open Vive.C.Scalar
open ScalarC.Workers (binding localIndex?)

private theorem names {x y : Variable} (h : x.place = y.place) : Variable.name x = Variable.name y := by
  unfold Variable.place at h
  split at h <;> split at h <;> simp_all

private theorem index {vs : List Variable} {i : Nat} {v : Variable}
    (unique : (vs.map Variable.name).Nodup) (found : vs[i]? = some v) :
    (vs.map Variable.place).idxOf v.place = i := by
  induction vs generalizing i with
  | nil => simp at found
  | cons t vs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    cases i with
    | zero => cases found; simp
    | succ i =>
      have hit : vs[i]? = some v := found
      have distinct : t.place ≠ v.place := fun eq =>
        fresh ((names eq) ▸ List.mem_map_of_mem (f := Variable.name) (List.mem_iff_getElem?.mpr ⟨i,hit⟩))
      simp [List.idxOf_cons, cond_eq_if, distinct, ih rest hit]

private theorem parsed_unique (h : Parser.parseWorker text = some worker) :
    (worker.vars.map Variable.name).Nodup := by
  unfold Parser.parseWorker at h
  exact (of_decide_eq_true (Option.filter_eq_some.mp h).2).1

abbrev Indexed (w : Worker) := ∀ (i : Nat) v, w.vars[i]? = some v → w.address v.place = i

theorem indexed (image : ScalarC.Image graph name symbol product) : Indexed image.definition.worker :=
  fun _ _ hit => index (parsed_unique image.definition.parsed) hit

private theorem param {w : Worker} {i : Nat} (hit : w.params[i]? = some v) : w.vars[i]? = some v := by
  rw [Worker.vars, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1, hit]

theorem param_binding {w : Worker} {i : Nat} (hit : w.params[i]? = some v) : binding w i = some v := by
  simp [binding,hit]

private theorem in_params {w : Worker} (inside : i < w.params.length) : binding w i = w.params[i]? := by
  simp [binding,inside]

private theorem local_at {w : Worker} (outside : w.params.length ≤ i) (hit : binding w i = some v) :
    v ∈ w.locals ∧ localIndex? v = some i := by
  simp [binding,List.getElem?_eq_none outside] at hit
  exact ⟨List.mem_of_find?_eq_some hit, by simpa using List.find?_some hit⟩

private def logical (w : Worker) (k : Nat) (v : Variable) :=
  if k < w.params.length then some k else localIndex? v

private theorem physical {w : Worker} (hit : binding w i = some v) :
    ∃ k : Nat, w.vars[k]? = some v ∧ logical w k v = some i := by
  by_cases inside : i < w.params.length
  · rw [in_params inside] at hit
    exact ⟨i,param hit,by simp [logical,inside]⟩
  obtain ⟨mem,id⟩ := local_at (by omega) hit
  obtain ⟨k,found⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨k + w.params.length,by simp [Worker.vars,List.getElem?_append_right,found],by simp [logical,id]; omega⟩

theorem Indexed.distinct (h : Indexed w) : Distinct w w.address := by
  intro i j x y xi yj diff same
  obtain ⟨k,left,xid⟩ := physical xi
  obtain ⟨l,right,yid⟩ := physical yj
  rw [h _ _ left, h _ _ right] at same
  subst l
  cases Option.some.inj (left.symm.trans right)
  exact diff (Option.some.inj (xid.symm.trans yid))

theorem Indexed.parameter {w : Worker} (h : Indexed w) {i : Nat} (hit : w.params[i]? = some v) :
    w.address v.place = i := h i _ (param hit)

/-- Values of the public parameters with their scalar carrier and
    word encoding. A vacant parameter needs no incoming value. -/
structure Arguments (w : Worker) (args : Slots) (values : List Int) : Prop where
  arity : args.size = w.params.length
  bound : ∀ (i : Nat) v u, w.params[i]? = some v → args[i]? = some (some u) →
    ∃ n, values[i]? = some n ∧ v.ty.Fits n ∧ Payload v.ty u n

theorem supplied_arg {i : Nat} (vacant : VacantLocals q count) (hit : (entrySlots q args)[i]? = some (some v)) :
    args[i]? = some (some v) := by
  rw [entry_vacant_locals vacant] at hit
  by_cases hi : i < args.size
  · rwa [Array.getElem?_append_left hi] at hit
  rw [Array.getElem?_append_right (by omega), Array.getElem?_replicate] at hit
  split at hit <;> cases hit

theorem Aligned.enter {q : CheckedProc} (layout : ScalarC.Workers.Signature q w)
    (vacant : VacantLocals q q.decl.locals.length) (h : Indexed w) (bound : Arguments w args values) :
    Aligned w w.address (w.storage values) (entrySlots q args) := by
  constructor
  · intro i v hit
    simp only [entry_vacant_locals vacant,Array.size_append,Array.size_replicate,bound.arity]
    by_cases inside : i < w.params.length
    · omega
    obtain ⟨mem,id⟩ := local_at (by omega) hit
    have ok := layout.2 v mem
    have args := congrArg List.length layout.1
    simp only [List.length_map] at args
    simp [id,Proc.slots,args] at ok
    exact ok.2
  · intro i v found
    obtain ⟨k,var,_⟩ := physical found
    refine ⟨values[k]?, by rw [Worker.storage, h _ _ var, var]; rfl, ?_⟩
    intro u held
    have passed := supplied_arg vacant held
    have inside := (Array.getElem?_eq_some_iff.mp passed).1
    rw [bound.arity] at inside
    rw [in_params inside] at found
    have same := (h _ _ var).symm.trans (h.parameter found)
    rw [same]
    exact bound.bound _ _ _ found passed

theorem Aligned.readParam {w : Worker} {i : Nat} (live : Aligned w w.address store slots)
    (h : Indexed w) (found : w.params[i]? = some v) (slot : slots[i]? = some (some u)) :
    ∃ n, store i = some ⟨v.ty, some n, true⟩ ∧ v.ty.Fits n ∧ Payload v.ty u n := by
  have value := live.read (param_binding found) slot
  rwa [h.parameter found] at value

end ViveProofs.Renderer.Workers
