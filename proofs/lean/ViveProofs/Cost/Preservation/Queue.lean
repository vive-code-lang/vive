-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Index

/-! Popping a claim and scheduling both outcomes for each parent maintains a duplicate-free queue. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

theorem exits_iff (k : Claim) (i : Formal) : k ∈ exits i ↔ formal k = i := by
  rcases k with ⟨_,_,side⟩; cases i; cases side <;> simp [exits,formal]

theorem claims_iff {xs : List Formal} : k ∈ xs.flatMap exits ↔ formal k ∈ xs := by
  simp [exits_iff]

theorem claims_length (xs : List Formal) : (xs.flatMap exits).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,show (exits k).length = 2 from rfl]; omega

theorem claims_nodup (h : (xs : List Formal).Nodup) : (xs.flatMap exits).Nodup := by
  induction xs with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨notin,tail_⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    refine List.pairwise_append.mpr ⟨by simp [exits],ih tail_,?_⟩
    intro x m y mem eq
    subst y
    exact notin ((exits_iff x k).mp m ▸ claims_iff.mp mem)

abbrev Queue := List Claim × Plan

structure Synced (s : Queue) : Prop where
  distinct : s.1.Nodup
  queued : ∀ k, k ∈ s.2 ↔ k ∈ s.1

theorem Synced.initial (ok : keys.Nodup) : Synced (keys,.ofList keys) :=
  ⟨ok,fun _=>by simp [Std.HashSet.mem_iff_contains]⟩

theorem Synced.pop (s : Synced (k::ks,q)) : Synced (ks,q.erase k) := by
  obtain ⟨no,tail_⟩ := List.nodup_cons.mp s.distinct
  refine ⟨tail_,fun x=>?_⟩
  have know : x ∈ q ↔ x = k ∨ x ∈ ks := (s.queued x).trans List.mem_cons
  by_cases eq : k = x
  · subst x; simp [no]
  simp [Std.HashSet.mem_erase,eq,Ne.symm eq,know]

private def send (s : Queue) (k : Claim) :=
  if s.2.contains k then s else (k :: s.1,s.2.insert k)

private theorem flattened (src : Queue) (ps : List Formal) :
    ps.foldl (fun st p=>(exits p).foldl send st) src = (ps.flatMap exits).foldl send src := by
  induction ps generalizing src <;> simp_all

private theorem push (ok : Synced s) (k : Claim) :
    Synced (send s k) ∧ (∀ j, j ∈ (send s k).1 ↔ j = k ∨ j ∈ s.1) ∧ (send s k).1.length ≤ s.1.length+1 := by
  unfold send
  split
  · rename_i h
    refine ⟨ok,fun j=>?_,by omega⟩
    exact ⟨Or.inr,fun hit=>hit.elim (fun eq=>eq.symm ▸ (ok.queued k).mp h) id⟩
  rename_i no
  have miss := mt (ok.queued k).mpr no
  refine ⟨⟨List.nodup_cons.mpr ⟨miss,ok.distinct⟩,?_⟩,fun _=>List.mem_cons,by simp⟩
  intro j
  change j ∈ s.2.insert k ↔ j ∈ k :: s.1
  rw [Std.HashSet.mem_insert,List.mem_cons,ok.queued j,beq_iff_eq,eq_comm (a:=k)]

private theorem batch (ok : Synced s) (xs : List Claim) :
    Synced (xs.foldl send s) ∧ (∀ j, j ∈ (xs.foldl send s).1 ↔ j ∈ xs ∨ j ∈ s.1) ∧
      (xs.foldl send s).1.length ≤ s.1.length + xs.length := by
  induction xs generalizing s with
  | nil => simp [ok]
  | cons k ks ih =>
    rw [List.foldl_cons,List.length_cons]
    obtain ⟨step,one,size⟩ := push ok k
    obtain ⟨post,many,more⟩ := ih step
    exact ⟨post,fun j=>by rw [many,one,List.mem_cons,or_assoc,or_left_comm],by omega⟩

/-- The queue contains one entry for each pending claim, independent
    of the multiplicity of edges in the parent index. -/
theorem revisited (ok : Synced (todo,queued)) (k : Claim) (back : Parents) :
    let ps := back.getD (formal k) []
    let out := revisit back k todo queued
    Synced out ∧ (∀ j, j ∈ out.1 ↔ formal j ∈ ps ∨ j ∈ todo) ∧ out.1.length ≤ todo.length + 2*ps.length := by
  dsimp only
  have eq : revisit back k todo queued = ((back.getD (formal k) []).flatMap exits).foldl send (todo,queued) := flattened _ _
  rw [eq]
  simpa only [claims_length,claims_iff] using batch ok ((back.getD (formal k) []).flatMap exits)

end ViveProofs.Cost.Preservation
