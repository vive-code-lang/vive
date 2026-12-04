-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.InputDomains

/-! Enumerate the packets of a declaration using its lexical domains.
    The length is computable from endpoint differences and row
    products before materializing packets. Signed intervals use
    biased order. Alternative rows include their inactive lanes. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Replay
namespace DomainList

def size (d : Domain) := d.hi.toNat + 1 - d.lo.toNat

def values (d : Domain) := (List.range (size d)).map (fun n => d.carrier (d.lo.toNat+n).toUInt64)

private theorem reverse (d : Domain) (w : UInt64) : d.carrier (d.carrier w) = w := by
  cases b : d.signed <;> simp [Domain.carrier,b,SignedWord.bias,UInt64.xor_assoc]

theorem value_mem : w ∈ values d ↔ d.contains w := by
  rw [Domain.between,UInt64.le_iff_toNat_le,UInt64.le_iff_toNat_le]
  constructor
  · intro h
    obtain ⟨n,mem,rfl⟩ := List.mem_map.mp h
    have lt := List.mem_range.mp mem
    unfold size at lt
    have := d.hi.toNat_lt
    rw [reverse,UInt64.toNat_ofNat_of_lt' (show d.lo.toNat+n < 2^64 by omega)]
    omega
  · rintro ⟨a,b⟩
    apply List.mem_map.mpr
    let n := (d.carrier w).toNat - d.lo.toNat
    refine ⟨n,List.mem_range.mpr (by unfold size n; omega),?_⟩
    have t : d.lo.toNat + n = (d.carrier w).toNat := by unfold n; omega
    rw [t]
    simpa using reverse d w

def count : Row → Nat
  | [] => 1
  | d::ds => size d * count ds

theorem present {ds : Row} (ok : ds.holds ws) : count ds ≠ 0 := by
  induction ds generalizing ws with
  | nil => decide
  | cons d ds ih =>
    cases ws with
    | nil => contradiction
    | cons w t =>
      have h := (Domain.between d w).mp ok.1
      simp only [UInt64.le_iff_toNat_le] at h
      have n : size d ≠ 0 := by unfold size; omega
      exact Nat.mul_ne_zero n (ih ok.2)

def row : Row → List Packet
  | [] => [[]]
  | d::ds => if count (d::ds) = 0 then [] else
      let rest := row ds
      (values d).flatMap fun w => rest.map (w::·)

theorem row_mem (r : Row) : ws ∈ row r ↔ r.holds ws := by
  induction r generalizing ws with
  | nil => cases ws <;> simp [row,Row.holds]
  | cons d r ih =>
    by_cases none : count (d::r) = 0
    · simp only [row,if_pos none,List.not_mem_nil,false_iff]
      exact fun h => present h none
    · cases ws <;> simp [row,none,Row.holds,List.mem_flatMap,List.mem_map,value_mem,ih]

def packets (s : Shape) := s.rows.flatMap row

theorem packet_mem (s : Shape) : ws ∈ packets s ↔ s.contains ws := by
  simp [packets,Shape.contains,List.mem_flatMap,row_mem]

def cardinality (s : Shape) := (s.rows.map count).sum

private theorem multiply (xs : List Nat) (n : Nat) : (xs.map (fun _ => n)).sum = xs.length*n := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem count_eq (r : Row) : (row r).length = count r := by
  induction r with
  | nil => rfl
  | cons d r ih =>
    rw [row]
    split
    · simp_all
    · simp [List.length_flatMap,ih,values,count,Function.comp_def,multiply]

theorem cardinality_eq (s : Shape) : (packets s).length = cardinality s := by
  simp [packets,cardinality,List.length_flatMap,count_eq]

end DomainList

end Replay

end Termination

end Vive.Compiler.Correspondence.Lexical
