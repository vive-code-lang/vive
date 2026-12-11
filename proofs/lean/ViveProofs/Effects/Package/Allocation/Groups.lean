-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Choice

/-! Each added slot extends the frame by its own name. Groups
    add precisely their declared width and preserve distinctness. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

def keys (s : Slots) := s.formals.toList.map (·.name)

structure Allocated (s : Slots) : Prop where
  once : (keys s).Nodup
  tracked : ∀ n ∈ keys s, Issued s.labels n

theorem allocated (inputs) : Allocated (reserve inputs) := ⟨by simp [keys,reserve],by simp [keys,reserve]⟩

structure Added (s t : Slots) (out : List String) : Prop where
  names : keys t = keys s ++ out
  valid : Allocated s → Allocated t

theorem Added.refl (s) : Added s s [] := ⟨(List.append_nil _).symm,id⟩

theorem Added.then_ (h : Added s t a) (j : Added t u b) : Added s u (a++b) :=
  ⟨by rw [j.names,h.names,List.append_assoc],fun ok => j.valid (h.valid ok)⟩

theorem Added.width (h : Added s t out) : t.formals.size = s.formals.size + out.length := by
  have eq := congrArg List.length h.names
  simpa [keys] using eq

theorem added (s : Slots) (f : Vive.Source.Formal) (source) :
    Added s (s.add f source).1 [(s.add f source).2] := by
  let n := choose s.labels f.name source
  have keys_ : keys (s.add f source).1 = keys s ++ [n] := by simp [keys,Slots.add,n]
  refine ⟨keys_,fun h => ?_⟩
  have fresh : n ∉ keys s := fun mem => choose_free _ _ _ (h.tracked _ mem)
  constructor
  · rw [keys_]
    apply List.pairwise_append.mpr
    refine ⟨h.once,by simp,?_⟩
    intro k has x here eq
    rw [eq,List.mem_singleton.mp here] at has
    exact fresh has
  · intro k mem
    rw [keys_,List.mem_append,List.mem_singleton] at mem
    change (s.labels.insert n SlotUse.assigned)[k]? = some .assigned
    rcases mem with old|rfl
    · have ne : n ≠ k := fun eq => fresh (eq.symm ▸ old)
      rw [Std.HashMap.getElem?_insert,if_neg (by simp [ne])]
      exact h.tracked _ old
    · exact Std.HashMap.getElem?_insert_self

private def One (s t : Group) := ∃ n, Added s.1 t.1 [n] ∧ t.2 = s.2.push n

private theorem collected (step : Group → α → Group) (one : ∀ s x, One s (step s x)) (xs : List α) (acc : Group)
    (h : Added s acc.1 acc.2.toList) :
    let out := xs.foldl step acc
    Added s out.1 out.2.toList ∧ out.2.size = acc.2.size + xs.length := by
  induction xs generalizing acc with
  | nil => exact ⟨h,rfl⟩
  | cons x xs ih =>
    obtain ⟨n,first,eq⟩ := one acc x
    have held : Added s (step acc x).1 (step acc x).2.toList := by rw [eq];simpa using h.then_ first
    obtain ⟨grown,bound⟩ := ih (step acc x) held
    rw [eq,Array.size_push] at bound
    simp only [List.foldl_cons,List.length_cons]
    exact ⟨grown,by omega⟩

structure Sized (input : Slots) (output : Group) (width : Nat) : Prop where
  added : Added input output.1 output.2.toList
  size : output.2.size = width

theorem Sized.count (ok : Sized s out n) : out.1.formals.size = s.formals.size+n := by
  rw [ok.added.width,Array.length_toList,ok.size]

private theorem group_run (step : Group → α → Group) (one : ∀ s x, One s (step s x)) (xs : List α) (s : Slots) :
    Sized s (xs.foldl step (s,#[])) xs.length := by
  obtain ⟨p,q⟩ := collected step one xs (s,#[]) (Added.refl s)
  exact ⟨p,by simpa using q⟩

theorem group (s : Slots) (hint carrier width live mode) : Sized s (s.group hint carrier width live mode) width := by
  let step := fun g i => addLane g hint carrier live mode i
  have one (g i) : One g (step g i) := ⟨_,added _ _ _,rfl⟩
  have result := group_run step one (Array.range width).toList s
  unfold Slots.group
  rw [←Array.foldl_toList]
  simpa only [Array.length_toList,Array.size_range] using result

theorem result (s : Slots) (carriers : Array String) : Sized s (s.result carriers) carriers.size := by
  have one (g i) : One g (resultLane g i) := ⟨_,added _ _ _,rfl⟩
  have p := group_run resultLane one carriers.toList.zipIdx s
  simpa only [Slots.result,List.length_zipIdx,Array.length_toList] using p

end ViveProofs.Effects.Package.Allocation
