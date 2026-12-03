-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Permissions
import Vive.Core.Optimize.Inputs

/-! The native input ABI transports retained references, words and
    descriptors in that order. Imported workers supply their own mask. -/
namespace ViveProofs.Inputs
open Vive.Core

def refs (q : CheckedProc) :=
  q.decl.args.zipIdx.filterMap fun (s,i) => if s.sharedReferenceInput then some i else none

def receive (q : CheckedProc) (rest : List Nat) :=
  match q.decl.nativeLeaf with
  | some (.linked w) => w.retained
  | _ => refs q ++ rest

private theorem more (t : InputPlan) (items : List Nat) :
    (t.more (k,items)).getD n [] = (if k = n then items else []) ++ t.getD n [] := by
  cases items
  · simp [InputPlan.more]
  by_cases eq : k = n <;> simp [InputPlan.more,eq,Std.HashMap.getD_insert]

private theorem searched {xs : List (String × α)} (miss : n ∉ xs.map Prod.fst) : xs.lookup n = none := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨k,v⟩ := head
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    have ne : (n == k) = false := by simpa using miss.1
    simpa [List.lookup,ne] using ih miss.2

private theorem enriched (xs : FormalPlan.Plan) (distinct : (xs.map Prod.fst).Nodup) (start : InputPlan) :
    (xs.foldl InputPlan.more start).getD n [] = (xs.lookup n).getD [] ++ start.getD n [] := by
  induction xs generalizing start with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k,vs⟩ := head
    obtain ⟨fresh,remaining⟩ := List.nodup_cons.mp distinct
    rw [List.foldl_cons,ih remaining,more]
    by_cases eq : n = k
    · subst k; simp [List.lookup,searched fresh]
    · have ne : (n == k) = false := by simpa using eq
      simp [List.lookup,ne,Ne.symm eq]

private theorem one (t : InputPlan) (q : CheckedProc) :
    (t.boundary q).getD n [] = if q.decl.name = n then receive q (t.getD n []) else t.getD n [] := by
  unfold InputPlan.boundary receive
  split
  · rename_i w leaf
    by_cases eq : q.decl.name = n <;> simp [eq,leaf,Std.HashMap.getD_insert]
  · change (t.more (q.decl.name,refs q)).getD n [] = _
    rw [more]
    split <;> simp

private theorem collect (qs : List CheckedProc) (unique : (qs.map (·.decl.name)).Nodup) (t : InputPlan) :
    (qs.foldl InputPlan.boundary t).getD n [] =
      (qs.find? (·.decl.name == n)).elim (t.getD n []) (receive · (t.getD n [])) := by
  induction qs generalizing t with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨fresh,un⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons,ih un,one]
    by_cases eq : q.decl.name = n
    · have absent : rest.find? (·.decl.name == n) = none := by
        apply List.find?_eq_none.mpr
        exact fun v m e => fresh (List.mem_map.mpr ⟨v,m,(eq_of_beq e).trans eq.symm⟩)
      simp [eq,absent]
    · simp [List.find?,eq,show (q.decl.name == n) = false by simpa using eq]

private theorem unique_words (h : Distinct g) : ((ScalarInputs.buildPlan g).map Prod.fst).Nodup := by
  rw [verified h,selected h.names]
  split
  · simp
  · simp only [groups,Kind.table,List.map_map]
    exact h

def inputs (g : Checked) (n : String) := mask (Kind.word.table g) n ++ mask (Kind.descriptor.table g) n

theorem ordered (h : Distinct g) :
    (InputPlan.analyze g).getD n [] = (g.findProc? n).elim (inputs g n) (receive · (inputs g n)) := by
  unfold InputPlan.analyze
  dsimp only
  rw [collect g.procs h,←Checked.findProc?_eq,enriched _ (unique_words h)]
  rw [verified h]
  unfold inputs mask
  simp only [ByteInputs.index,Std.HashMap.getD_eq_getD_getElem?,FormalPlan.index_lookup]
  rfl

def HoldsRef (q : CheckedProc) (i : Nat) :=
  ∃ s, q.decl.args[i]? = some s ∧ s.live ∧ s.origins = none ∧ ∃ t, s.ty = .ref t

private theorem shared (s : Slot) : s.sharedReferenceInput ↔ s.live ∧ s.origins = none ∧ ∃ t, s.ty = .ref t := by
  unfold Slot.sharedReferenceInput
  cases s.ty <;> simp [and_assoc]

private theorem reference : i ∈ refs q ↔ HoldsRef q i := by
  simp [refs,HoldsRef,List.mem_filterMap,Prod.exists,List.mk_mem_zipIdx_iff_getElem?,shared]

def Contract (g : Checked) (q : CheckedProc) (i : Nat) : Prop := match q.decl.nativeLeaf with
  | some (.linked w) => i ∈ w.retained
  | _ => HoldsRef q i ∨ Kind.word.allow g (q.decl.name,i) ∨ Kind.descriptor.allow g (q.decl.name,i)

def Retained (g : Checked) (name : String) (i : Nat) :=
  ∃ q ∈ g.procs, q.decl.name = name ∧ Contract g q i

private theorem allowed (h : Distinct g) : i ∈ inputs g n ↔ Kind.word.allow g (n,i) ∨ Kind.descriptor.allow g (n,i) := by
  simp only [inputs,List.mem_append,mask_iff h.names,Kind.solution]

theorem at_worker (h : Distinct g) (read : g.findProc? n = some q) :
    i ∈ (InputPlan.analyze g).getD n [] ↔ Contract g q i := by
  have eq := (h.find.mp read).2
  rw [ordered h,read]
  change i ∈ receive q (inputs g n) ↔ _
  unfold receive Contract
  split
  · rfl
  · simp [List.mem_append,reference,allowed h,eq]

/-- Every published retained position is justified by its native
    provider, live shared reference, or certified forwarding graph. -/
theorem retained_iff (h : Distinct g) : i ∈ (InputPlan.analyze g).getD n [] ↔ Retained g n i := by
  constructor
  · intro m
    cases hit : g.findProc? n
    · rw [ordered h,hit] at m
      have bad {k : Kind} (x : k.allow g (n,i)) : False := by
        obtain ⟨q,v,name,_⟩ := k.allowed.mp x
        rw [h.find.mpr ⟨v,name⟩] at hit
        cases hit
      exact ((allowed h).mp m).elim (fun x => (bad x).elim) (fun x => (bad x).elim)
    rename_i q
    obtain ⟨v,eq⟩ := h.find.mp hit
    exact ⟨q,v,eq,(at_worker h hit).mp m⟩
  · rintro ⟨q,m,n,valid⟩
    exact (at_worker h (h.find.mpr ⟨m,n⟩)).mpr valid

end ViveProofs.Inputs
