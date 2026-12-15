-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ordinal.Trips
import Vive.Core.Native.ViewC.Ordinal.Flow

/-! An ordinal counts returns to the source head within the current
    activation. Every possible raw exit is checked, including failed
    native calls. The invariant holds on arbitrary finite prefixes. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Optimizer.Elision (values Form)
variable {x y k : UInt64}

def progress (lap : Nat) (back : Bool) := if back then lap+1 else lap

inductive Path (q : CheckedProc) (head : Nat) (members : List Nat) (policy : RunPolicy) (start : Slots) :
    Nat → Nat → Slots → Prop where
  | enter : Path q head members policy start 0 head start
  | edge (prev : Path q head members policy start i pc s) (here : pc ∈ members) (there : dst ∈ members)
      (step : RawStep q policy pc s dst t) : Path q head members policy start (progress i (dst == head)) dst t

structure Holds (row : Mark) (start : Slots) (last lap : Nat) (s : Slots) : Prop where
  through : lap ≤ last
  active : row.active → lap < last
  describes : Describes row.fields start lap s

private theorem present {rows : Marks} {pc : Nat} {p : Mark → Bool} (hit : rows[pc]?.any p) :
    rows[pc]? = some (rows.getD pc {}) ∧ p (rows.getD pc {}) := by
  cases found : rows[pc]? <;> simp_all [Std.HashMap.getD_eq_getD_getElem?]

theorem Holds.enter (cert : Audit q head members l) (opened : Opened l s x y k) : Holds (cert.rows.getD head {}) s j 0 s := by
  have first := (present (Bool.and_eq_true_iff.mp cert.valid).1).2
  obtain ⟨pass,check⟩ := Bool.and_eq_true_iff.mp first
  refine ⟨Nat.zero_le _,fun h => ?_,?_⟩
  · change (!(cert.rows.getD head {}).active) = true at pass
    simp [h] at pass
  · intro a f found
    have ok : starts l a f := List.all_eq_true.mp check (a,f) found
    simp only [starts,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with hit | pinned
    · simp [number,hit,Same]
    obtain ⟨⟨key,n⟩,mem,eq⟩ := List.any_eq_true.mp pinned
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    obtain ⟨rfl,hit⟩ := eq
    simp [number,hit,Same,opened.pins _ _ mem]

theorem Holds.step (cur : Holds row start j i s) (opened : Opened l start x y k) (final : FinalTest l x y k j)
    (run_ : Executed e s t) (proof : row.after l e b dest) : Holds dest start j (progress i b) t := by
  have strict (seen : row.passes l e) : i < j := by
    obtain old | more := Bool.or_eq_true_iff.mp seen
    · exact cur.active old
    · exact run_.passes opened final cur.describes cur.through more
  obtain ⟨active,fields⟩ := Bool.and_eq_true_iff.mp proof
  have valid : Describes dest.fields start (progress i b) t := by
    intro v f found
    have hit := beq_iff_eq.mp (List.all_eq_true.mp fields (v,f) found)
    have eq := run_.follows cur.describes hit
    cases b <;> simpa [progress] using eq
  cases b
  · exact ⟨cur.through,fun h => strict (by simpa [h] using active),valid⟩
  · have ⟨a,c⟩ := Bool.and_eq_true_iff.mp active
    exact ⟨strict a,fun h => by simp [h] at c,valid⟩

theorem ordinal (cert : Audit q head members l) (opened : Opened l start x y k) (final : FinalTest l x y k j)
    (shape : q.decl.slots.length ≤ start.size) (path : Path q head members policy start i pc s) :
    Holds (cert.rows.getD pc {}) start j i s := by
  suffices cert.rows[pc]? = some (cert.rows.getD pc {}) ∧
      q.decl.slots.length ≤ s.size ∧ Holds (cert.rows.getD pc {}) start j i s by exact this.2.2
  induction path with
  | enter => exact ⟨(present (Bool.and_eq_true_iff.mp cert.valid).1).1,shape,Holds.enter cert opened⟩
  | edge prev here there step ih =>
    obtain ⟨ins,e,code,edge,run_⟩ := crossed step ih.2.1
    have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert.valid).2 _ here
    rw [ih.1,Option.all_some,code,Option.any_some] at checked
    have proof := List.all_eq_true.mp checked _ edge
    simp only [List.contains_iff_mem.mpr there,Bool.not_true,Bool.false_or] at proof
    obtain ⟨known,after⟩ := present proof
    exact ⟨known,(Optimizer.Elision.same_size step) ▸ ih.2.1,ih.2.2.step opened final run_ after⟩

end ViveProofs.Renderer.Views.Ordinal
