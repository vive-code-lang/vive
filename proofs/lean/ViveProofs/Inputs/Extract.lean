-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Possible

/-! Extracting the active rules preserves declaration order and
    alternative multiplicity in the grouped formal masks. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

private def Aligned (bits : Array Bool) (p : Available) (base : Nat) (xs : List Rule) :=
  ∀ i r, xs[i]? = some r → (bits[base + i]! ↔ Contains p r.2)

private theorem at_start (s : Summaries) (eq : rs.toList = flatten s) (sol : Solution rs bits) :
    Aligned bits (Possible s) 0 (flatten s) := by
  rintro i ⟨k,vs⟩ h
  rw [←eq,Array.getElem?_toList] at h
  rw [Nat.zero_add,sol.2 i (Array.getElem?_eq_some_iff.mp h).1,applies_iff h,equivalent eq]

private theorem level (rs : Rules) (a : Nat × Array Nat) (h : Aligned bits p a.1 (names name rs)) :
    let z := rs.foldl (record bits) a
    z.1 = a.1 + rs.length ∧ z.2.toList = a.2.toList ++ slots p rs := by
  dsimp only
  induction rs generalizing a with
  | nil => simp [slots]
  | cons r t ih =>
    obtain ⟨i,needs⟩ := r
    let q := record bits a (i,needs)
    have first := h 0 ((name,i),needs) rfl
    have rest : Aligned bits p q.1 (names name t) := by
      intro j v eq
      have m := h (j+1) v eq
      simpa [q,record,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using m
    obtain ⟨n,rows⟩ := ih q rest
    rw [List.foldl_cons,n,rows]
    have ok : bits[a.1]! ↔ Contains p needs := first
    classical
    by_cases k : Contains p needs <;> simp [q,record,ok,k,slots,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private abbrev Dest := Nat × Array (String × List Nat)

private def write (bits : Array Bool) (dest : Dest) (r : String × Rules) : Dest :=
  let v := r.2.foldl (record bits) (dest.1,#[])
  (v.1,dest.2.push (r.1,v.2.toList))

private theorem assembled (s : Summaries) (a : Dest) (h : Aligned bits p a.1 (flatten s)) :
    (s.foldl (write bits) a).2.toList = a.2.toList ++ groups s p := by
  induction s generalizing a with
  | nil => simp [groups]
  | cons r rest ih =>
    obtain ⟨name,rs⟩ := r
    let n := names name rs
    change Aligned bits p a.1 (n ++ flatten rest) at h
    have one : Aligned bits p a.1 n := by
      intro i row eq
      exact h _ _ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).1]; exact eq)
    obtain ⟨size,read⟩ := level rs (a.1,#[]) one
    let new := write bits a (name,rs)
    have more : Aligned bits p new.1 (flatten rest) := by
      intro i row eq
      have key := h (n.length + i) row (by rw [List.getElem?_append_right (by omega),show n.length + i - n.length = i by omega]; exact eq)
      change bits[(rs.foldl (record bits) (a.1,#[])).1 + i]! ↔ _
      rw [size]
      simpa [n,names,Nat.add_assoc] using key
    rw [List.foldl_cons,ih new more]
    simp [new,write,read,groups]

theorem extracted (s : Summaries) (eq : rs.toList = flatten s) (sol : Solution rs bits) :
    extract bits s = groups s (Possible s) := assembled s (0,#[]) (at_start s eq sol)

theorem fallback (s : Summaries) :
    supported s = if (flatten s).isEmpty then [] else groups s (Possible s) := by
  obtain ⟨eq,h⟩ := built s
  have emp : (network s).rules.isEmpty = (flatten s).isEmpty := by simp [←eq]
  obtain ⟨bits,solve_,ok⟩ := propagates h
  unfold supported
  dsimp only
  rw [emp,solve_,Option.getD_some,extracted s eq ok]

end ViveProofs.Inputs
