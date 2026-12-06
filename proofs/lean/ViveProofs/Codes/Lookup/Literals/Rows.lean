-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Literals.Steps
import ViveProofs.Codes.Lookup.Producer.Capacity

/-! The comparison chain returns the same result as the packed
    search on the same lexical keys. -/
namespace ViveProofs.Codes.Lookup.Literals
open Vive.Surface.Frame.CodeLookup.Literals
open Vive.Surface.Frame.CodeLookup.Packing (Item)
open Vive.Core Reference

def found (pc n : Nat) := pc+1 + 2*(positions n).length

def Rows (q : CheckedProc) (pc : Nat) : List Item → Prop
  | [] => q.code[pc]? = some (.ret false)
  | (key,tag)::tail =>
    let pass := found pc key.size
    q.code[pc]? = some (.step (.cmp .eq (.reg 2) (.lit key.size.toUInt64)) (pc+1) (pass+2)) ∧
    Steps q key (pass+2) (pc+1) (positions key.size) ∧
    q.code[pass]? = some (.step (.set 1 (.lit tag.toUInt64)) (pass+1) (pass+1)) ∧
    q.code[pass+1]? = some (.ret true) ∧ Rows q (pass+2) tail

instance rowDecision [DecidableEq Instr] (q : CheckedProc) (pc : Nat) (keys : List Item) :
    Decidable (Rows q pc keys) :=
  match keys with
  | [] => by unfold Rows; infer_instance
  | (key,_)::tail => by
    unfold Rows
    letI := rowDecision q (found pc key.size+2) tail
    infer_instance

structure ResultFor (input : List UInt8) (keys : List Item) (out : Option UInt64) : Prop where
  hit : ∀ it ∈ keys, it.1.toList = input → out = some it.2.toUInt64
  miss : (∀ it ∈ keys, it.1.toList ≠ input) → out = none

theorem resultFor (ok : Producer.Admissible keys) (cap : Producer.Capacity keys) (input) :
    ResultFor input keys.toList (query (Producer.generated keys) input) := by
  constructor
  · intro it mem eq
    rw [←eq]
    have nonempty := (ok.bounds _ mem).1
    have nz : 0 < it.1.size := by apply Nat.pos_of_ne_zero; simpa using nonempty
    exact Producer.query_hit cap.fit (Producer.consistent_of_nodup ok.unique) mem nz
  · intro absent
    cases got : query (Producer.generated keys) input with
    | none => rfl
    | some v =>
      obtain ⟨tag,hit,_⟩ := Producer.query_member cap.fit got
      exact (absent _ hit (by simp)).elim

private theorem ResultFor.tail (plan : ResultFor input (k::ks) out) (h : k.1.toList ≠ input) :
    ResultFor input ks out :=
  ⟨fun it mem => plan.hit it (List.mem_cons_of_mem _ mem),
   fun tail => plan.miss (List.forall_mem_cons.mpr ⟨h,tail⟩)⟩

def Bounded (keys : List Item) (limit : UInt64) := ∀ it ∈ keys, it.1.size ≤ limit.toNat

instance : Decidable (Bounded keys limit) := by unfold Bounded; infer_instance

theorem Rows.run (rows : Rows q pc keys) (valid : Bounded keys limit) (result : ResultFor a.data keys out) :
    ∀ v, Finishes p q a pc v out := by
  induction keys generalizing pc with
  | nil =>
    rw [result.miss (by simp)]
    exact fun _ => refuse rows
  | cons it rest ih =>
    obtain ⟨key,tag⟩ := it
    obtain ⟨read,steps,yes,ret_,tail⟩ := rows
    have next (absent : key.toList ≠ a.data) :=
      ih tail (List.forall_mem_cons.mp valid).2 (result.tail absent)
    intro v
    refine branch read (a.n = key.size.toUInt64) rfl ?_ ?_
    · intro eq
      have bound : key.size < UInt64.size :=
        Nat.lt_of_le_of_lt ((List.forall_mem_cons.mp valid).1) limit.toNat_lt
      have len : a.len = key.size := by
        simpa [a.size,UInt64.toNat_ofNat_of_lt' bound] using congrArg UInt64.toNat eq
      refine steps.run len (fun _ h => h) ?_ ?_ v
      · intro h x
        rw [result.hit (key,tag) (List.mem_cons_self ..) ((full_iff len).mp h).symm]
        exact commit yes ret_
      · intro h
        exact next (fun eq => h ((full_iff len).mpr eq.symm))
    · intro wrong
      refine next ?_ v
      intro eq
      have len : key.size = a.len := by simpa [Input.data] using congrArg List.length eq
      exact wrong (by rw [len])

end ViveProofs.Codes.Lookup.Literals
