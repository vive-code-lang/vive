-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.BankWrites.Walk

/-! The emitted mask records each demanded byte-view position whose
    bank can change, in its original formal order. -/
namespace ViveProofs.Packages.BankWrites
open Vive.Core BankEffects

def parameter (q : CheckedProc) := ProcInstance.mk q.decl.name (q.decl.params.map Ty.var)

def Demanded (p : Checked) (banked : String → Bool) (k : Formal) :=
  ∃ q ∈ p.procs, banked q.decl.name ∧ k.1 = parameter q ∧ ∃ s, q.decl.args[k.2]? = some s ∧ s.ty.isByteView

theorem demand_iff : k ∈ demand p banked ↔ Demanded p banked k := by
  rw [demand,List.mem_flatMap]
  constructor
  · rintro ⟨q,pub,hit⟩
    dsimp only at hit
    split at hit
    · cases hit
    rename_i need
    obtain ⟨⟨s,i⟩,slot,out⟩ := List.mem_filterMap.mp hit
    split at out
    · rename_i ty
      cases Option.some.inj out
      exact ⟨q,pub,by simpa using need,rfl,s,List.mk_mem_zipIdx_iff_getElem?.mp slot,ty⟩
    · contradiction
  · rintro ⟨q,m,flag,eq,s,hit,ty⟩
    refine ⟨q,m,?_⟩
    simp only [flag,Bool.not_true,Bool.false_eq_true,if_false]
    refine List.mem_filterMap.mpr ⟨(s,k.2),List.mk_mem_zipIdx_iff_getElem?.mpr hit,?_⟩
    change (if s.ty.isByteView then some (parameter q,k.2) else none) = some k
    rw [if_pos ty,←eq]

private theorem absent (m : Reached [] next k) : False := by
  induction m with
  | root h => cases h
  | step _ _ _ ih => exact ih

private theorem empty (next : Outgoing) : affected [] next = .ok [] := by
  obtain ⟨keys,ok⟩ := (affected_ok _ _).mpr (show Finite [] next from ⟨[],by simp,by simp⟩)
  rw [ok,List.eq_nil_iff_forall_not_mem.mpr fun _ m => absent ((affected_iff ok).mp m).1]

def outgoing (p : Checked) (procs : Std.HashMap String CheckedProc) := next? p.methods (index procs)

private theorem run (p : Checked) (procs) (banked) :
    byteBankWrites p procs banked = (affected (demand p banked) (outgoing p procs)).map fun keys =>
      masks (demand p banked) (.ofList keys) := by
  unfold outgoing byteBankWrites
  cases demand p banked with
  | nil => rw [empty]; rfl
  | cons q qs =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,pure_bind]
    cases affected (q::qs) (next? p.methods (index procs)) <;> rfl

theorem admits (p : Checked) (procs) (banked) :
    (∃ out, byteBankWrites p procs banked = .ok out) ↔ Finite (demand p banked) (outgoing p procs) := by
  rw [run,←affected_ok]
  cases affected (demand p banked) (outgoing p procs) <;> simp [Except.map]

private theorem list (rs : List Formal) (seen : Std.HashSet Formal) (n : String) :
    (masks rs seen).getD n [] =
      rs.filterMap (fun r => if r.1.name = n ∧ seen.contains r then some r.2 else none) := by
  induction rs with
  | nil => simp [masks]
  | cons k ks ih =>
    unfold masks at ih ⊢
    rw [List.foldr_cons,List.filterMap_cons]
    by_cases use_ : seen.contains k
    · by_cases eq : k.1.name = n <;>
        simp [use_,eq,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_alter,←ih]
    · simp [use_,ih]

noncomputable def positions (roots : List Formal) (next : Outgoing) (name : String) := by
  classical
  exact roots.filterMap fun k => if k.1.name = name ∧ Conflict next k then some k.2 else none

private theorem picks {xs : List α} {f g : α → Option β} (same : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hit,rest⟩ := List.forall_mem_cons.mp same
    rw [List.filterMap_cons,List.filterMap_cons,hit,ih rest]

theorem ordered (ok : byteBankWrites p procs banked = .ok table) :
    table.getD name [] = positions (demand p banked) (outgoing p procs) name := by
  rw [run] at ok
  cases h : affected (demand p banked) (outgoing p procs) <;> rw [h] at ok
  · cases ok
  cases ok
  rw [list]
  classical
  unfold positions
  apply picks
  intro k m
  have root : Reached (demand p banked) (outgoing p procs) k := .root m
  simp [Std.HashSet.contains_ofList,affected_iff h,root]

def Needs (p : Checked) (procs : Std.HashMap String CheckedProc) (banked : String → Bool) (name : String) (i : Nat) :=
  ∃ k, Demanded p banked k ∧ k.1.name = name ∧ k.2 = i ∧ Conflict (outgoing p procs) k

theorem position_iff (ok : byteBankWrites p procs banked = .ok table) :
    i ∈ table.getD name [] ↔ Needs p procs banked name i := by
  classical
  rw [ordered ok]
  simp [positions,List.mem_filterMap,demand_iff,Needs,and_assoc,and_comm,and_left_comm]

end ViveProofs.Packages.BankWrites
