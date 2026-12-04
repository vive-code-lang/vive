-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Matrix.Store

/-!
The checked matrix worker runs a stateful inner reduction once per row. Each outer induction step threads both the host environment and the updated memory into the next row.
-/

namespace ViveProofs.Arithmetic.Ambient.Region.Matrix

open Vive Core Reference
open Reference.Ambient.Region (Plan Point Atom Rule)
open Reference.Ambient.Region.Matrix (Map Code Ready)
open Provider (Execution)
variable {d : Map} {p : Checked} {q : CheckedProc} {x : Reference.Ambient.Region.Input} {pt : Point d.inner} {s : Slots}
variable {policy : RunPolicy} {oracle : Provider.Oracle σ} {host : IEEE.Ambient.Formula.Host σ}
variable (code : Code d p q)
variable (provides : Service code.cycle oracle host)

private theorem advance {row bound : UInt64} (h : row < bound) : (row+1).toNat = row.toNat+1 := by
  have a := UInt64.lt_iff_toNat_lt.mp h
  have b := UInt64.toNat_lt bound
  rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]

include provides in
theorem progress (n : Nat) (safe : Ready d x) (remaining : (x.words 2).toNat - x.row.toNat = n)
    (current : State (d.inner.start x) q s d.inner.bound) :
    Sees p policy oracle q code.head s x.mem st res mem last ↔
      d.fold host x n st mem last ∧ res = .returned true (reply d x) := by
  induction n generalizing x s st with
  | zero =>
    have end_ : ¬ x.row < x.words 2 := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [show Sees p policy oracle q code.head s x.mem st res mem last ↔
      Sees p policy oracle q (if x.row < x.words 2 then code.yes else code.no) s x.mem st res mem last from branch code current,if_neg end_]
    rw [show Sees p policy oracle q code.no s x.mem st res mem last ↔
      res = .returned true (reply d x) ∧ mem = x.mem ∧ last = st from finish code current]
    change _ ↔ (mem = x.mem ∧ last = st) ∧ _
    exact and_comm
  | succ n ih =>
    have lt : x.row < x.words 2 := by rw [UInt64.lt_iff_toNat_lt]; omega
    have inner : Reference.Ambient.Region.Ready d.inner x := safe.read x.mem x.row lt
    obtain ⟨t,entry,first⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.setup (prepare inner.seed) current
    change Same p policy oracle q x.mem code.yes s code.cycle.head t at first
    let after := fun v mid => d.fold host (d.next x v) n mid mem last ∧ res = .returned true (reply d x)
    have exit_ i v t h (running : State ⟨x,i,v⟩ q t d.inner.invariant) :
        Sees p policy oracle q code.cycle.done t x.mem h res mem last ↔ after v h := by
      obtain ⟨t',new,done⟩ := saved (policy := policy) (oracle := oracle) (st := h) (res := res) (mem := mem) (last := last)
        code running safe lt
      have next : ((d.next x v).words 2).toNat - (d.next x v).row.toNat = n := by
        simp only [Map.next,advance lt]
        omega
      change Sees p policy oracle q code.cycle.done t x.mem h res mem last ↔
        Sees p policy oracle q code.head t' (d.next x v).mem h res mem last at done
      change State (d.inner.start (d.next x v)) q t' d.inner.bound at new
      rw [done,ih (next_ready safe v) next new,same_reply d (x := d.next x v) (y := x) ⟨rfl,rfl⟩]
    rw [show Sees p policy oracle q code.head s x.mem st res mem last ↔
      Sees p policy oracle q (if x.row < x.words 2 then code.yes else code.no) s x.mem st res mem last from branch code current,if_pos lt,same first]
    have run := cycleRun (st := st) inner code.cycle provides after exit_ _ _ _ entry (by simp) rfl
    change Sees p policy oracle q code.cycle.head t x.mem st res mem last ↔
      ∃ v mid, d.inner.sum x host st v mid ∧ after v mid at run
    rw [run]
    constructor
    · rintro ⟨v,h,start,tail,ok⟩
      exact ⟨⟨v,h,start,tail⟩,ok⟩
    · rintro ⟨⟨v,h,start,tail⟩,ok⟩
      exact ⟨v,h,start,tail,ok⟩

include provides in
theorem execution (safe : Ready d x) (start : x.row = 0) :
    Sees p policy oracle q 0 (entrySlots q (d.inner.arguments x)) x.mem st res mem last ↔
      d.fold host x (x.words 2).toNat st mem last ∧ res = .returned true (reply d x) := by
  obtain ⟨t,init,first⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.begin_
    (by simp [Safe,Rule.ready,Plan.start,start]) (entered (x := x) code.aligned)
  change Same p policy oracle q x.mem 0 (entrySlots q (d.inner.arguments x)) code.head t at first
  rw [same first]
  exact progress code provides _ safe (by simp [start]) init

include provides in
theorem invocation (safe : Ready d x) (start : x.row = 0) :
    (∃ ret, Execution p policy oracle (Machine.frame q (d.inner.arguments x)) [] x.mem st ret mem last ∧
      visible q.decl.args.length ret = res) ↔
      d.fold host x (x.words 2).toNat st mem last ∧ res = .returned true (reply d x) :=
  execution code provides safe start

end ViveProofs.Arithmetic.Ambient.Region.Matrix
