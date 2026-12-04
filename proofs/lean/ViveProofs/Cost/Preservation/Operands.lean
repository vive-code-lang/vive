-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Index
import ViveProofs.Cost.Worklist

/-! The number of distinct demands and the total forwarding multiplicity are each bounded by the input’s call-argument count. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

abbrev Rows := List (String × Array Instr)

/-- A source formal is paired with the target formal it supplies.
    Positions belonging to locals are included in this upper bound. -/
def slots (src : String) : Instr → List Edge
  | .step (.call dst _ args _) .. => args.zipIdx.map fun (i,j) => ((src,i),(dst,j))
  | _ => []

def operands (row : String × Array Instr) := row.2.toList.flatMap (slots row.1)
def uses (rows : Rows) := rows.flatMap operands

def arity : Instr → Nat
  | .step (.call _ _ args _) .. => args.length
  | _ => 0

private theorem width (n : String) (ins : Instr) : (slots n ins).length = arity ins := by
  unfold slots arity
  split <;> simp

theorem operands_count (row) : (operands row).length = Worklist.weight arity row.2.toList := by
  simp [operands,List.length_flatMap,width,Worklist.weight]

theorem uses_count (rows) : (uses rows).length = Worklist.weight (fun x => Worklist.weight arity x.2.toList) rows := by
  simp [uses,List.length_flatMap,operands_count,Worklist.weight]

theorem produced (h : x ∈ forwards code want) (n : String) : x ∈ (operands (n,code)).map Prod.snd := by
  obtain ⟨dst,j⟩ := x
  obtain ⟨_,_,_,_,_,i,at_,input,_⟩ := forwards_iff.mp h
  refine List.mem_map.mpr ⟨((n,i),dst,j),List.mem_flatMap.mpr ⟨_,at_,?_⟩,rfl⟩
  exact List.mem_map.mpr ⟨(i,j),input,rfl⟩

theorem requested (n : String) (h : x ∈ demands code) : x ∈ (operands (n,code)).map Prod.snd := by
  simp only [demands] at h
  split at h <;> first | contradiction | exact produced h n

private def filter (f : Formal) (e : Edge) := if e.1 == f then some e.2 else none

private def toFormal (i : Nat) : Instr → List Formal
  | .step (.call dst _ args _) .. => args.zipIdx.filterMap fun (a,j) => if a == i then some (dst,j) else none
  | _ => []

private theorem row (n : String) (i : Nat) (ins : Instr) :
    (slots n ins).filterMap (filter (n,i)) = toFormal i ins := by
  unfold slots toFormal
  split <;> simp [List.filterMap_map,filter,Function.comp_def]

private theorem forward (n : String) (i : Nat) (code : Array Instr) :
    forwards code (· == i) = (operands (n,code)).filterMap (filter (n,i)) := by
  change code.toList.flatMap (toFormal i) = _
  simp [operands,List.filterMap_flatMap,row]

private theorem count (f : Formal) (es : List Edge) :
    (es.filterMap (filter f)).length = (es.map Prod.fst).count f := by
  induction es with
  | nil => rfl
  | cons e _ ih =>
    by_cases eq : e.1 = f <;> simp [filter,eq,List.count_cons,ih]

private theorem sub {xs : Rows} (member : x ∈ xs) : (operands x).Sublist (uses xs) := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp member with rfl|tail_
    · exact List.sublist_append_left _ _
    exact (ih tail_).trans (List.sublist_append_right _ _)

structure Input (lookup : Bodies) (names : List Formal) (rows : Rows) : Prop where
  inventory : ∀ n code, lookup n = some code → (n,code) ∈ rows
  roots : names ⊆ (uses rows).map Prod.snd
  size : names.length ≤ (uses rows).length

theorem Input.child {child : Formal} (s : Input lookup names rows) (h : child ∈ children lookup f) :
    child ∈ (uses rows).map Prod.snd := by
  unfold children at h
  cases key : lookup f.1 <;> rw [key] at h
  · contradiction
  simp only [Option.elim_some] at h
  exact ((sub (s.inventory _ _ key)).map Prod.snd).subset (produced h f.1)

theorem Input.occurrences (s : Input lookup names rows) (f : Formal) :
    (children lookup f).length ≤ ((uses rows).map Prod.fst).count f := by
  cases f with
  | mk n i =>
    unfold children
    cases key : lookup n <;> simp only [key,Option.elim_none,Option.elim_some]
    · exact Nat.zero_le _
    rw [forward n,count]
    exact List.Sublist.count_le _ ((sub (s.inventory _ _ key)).map Prod.fst)

private theorem one (ss : List Formal) (once : ss.Nodup) (x : Formal) : ss.count x ≤ 1 := by
  induction ss with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨miss,tail_⟩ := List.nodup_cons.mp once
    by_cases eq : k = x
    · subst x; simp [List.count_eq_zero.mpr miss]
    simpa [List.count_cons,eq] using ih tail_

private theorem row_count (xs : List Formal) (snd : Formal) (ys : List Formal) :
    Worklist.weight ((snd::ys).count ·) xs = Worklist.weight (ys.count ·) xs + xs.count snd := by
  induction xs with
  | nil => simp
  | cons k ks ih =>
    rw [Worklist.weight_cons,ih,Worklist.weight_cons,List.count_cons,List.count_cons]
    by_cases eq : k = snd
    · simp [eq]; omega
    simp [eq,Ne.symm eq]; omega

private theorem sum_le (xs : List Formal) (ys : List Formal) (once : xs.Nodup) :
    Worklist.weight (ys.count ·) xs ≤ ys.length := by
  induction ys with
  | nil => clear once; induction xs <;> simp_all [Worklist.weight]
  | cons y ys ih =>
    rw [List.length_cons,row_count]
    have single := one xs once y
    omega

theorem Input.links_le (s : Input lookup names rows) (once : work.Nodup) :
    (links lookup work).length ≤ (uses rows).length := by
  let src := (uses rows).map Prod.fst
  have weight : (links lookup work).length ≤ Worklist.weight (src.count ·) work := by
    clear once
    induction work with
    | nil => simp [links]
    | cons k ks ih =>
      change ((children lookup k).map (k,·) ++ links lookup ks).length ≤ _
      rw [List.length_append,List.length_map,Worklist.weight_cons]
      exact Nat.add_le_add (s.occurrences k) ih
  simpa [src] using Nat.le_trans weight (sum_le _ _ once)

theorem Input.work_le (s : Input lookup names rows) (d : discovery lookup names = .ok work) :
    work.length ≤ (uses rows).length := by
  obtain ⟨once,all,_⟩ := Vive.Analysis.Reachable.reachableFromRoots_exact d
  have found (x) (mem : x ∈ work) : x ∈ (uses rows).map Prod.snd := by
    cases (all _).mp mem with
    | root m => exact s.roots m
    | step _ h m => cases Except.ok.inj h; exact s.child m
  simpa only [Worklist.weight_one,List.length_map] using Worklist.within (f:=fun _=>1) once (fun i m _ => found i m)

end ViveProofs.Cost.Preservation
