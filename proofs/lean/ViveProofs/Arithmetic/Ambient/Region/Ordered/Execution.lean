-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Ordered.Step

/-!
The checked postlude reloads its operands in each iteration, preserving the order of numerical calls and stores. The prefix and postlude compose through their common memory and service state.
-/

namespace ViveProofs.Arithmetic.Ambient.Region.Ordered

open Vive Core Reference
open Reference.Ambient.Region (Input Plan Point Atom PortKind Rule Lane)
open Reference.Ambient.Region.Matrix (Map)
open Reference.Ambient.Region.Ordered (Code Tail Ready head term operation write fold)
open IEEE.Ambient (bits wordBits)
open Matrix (SameArgs reply)
variable {t : Tail} {d : Map} {p : Checked} {q : CheckedProc} {x : Input} {i : UInt64} {s : Slots}
variable {policy : RunPolicy} {oracle : Provider.Oracle σ} {host : IEEE.Ambient.Formula.Host σ}
variable (code : Code t d p q)
variable (supplies : Provides code.call oracle host)
include supplies

theorem postlude (n : Nat) (safe : Ready t d x) (count : (x.words 2).toNat-i.toNat = n)
    (h : State (t.point d x i) q s (t.start d)) :
    Sees p policy oracle q code.begin_ s x.mem st res mem last ↔
      fold d host x i.toNat n st mem last ∧ res = .returned true (Matrix.reply d x) := by
  induction n generalizing x s i st with
  | zero =>
    have end_ : ¬ i < x.words 2 := by rw [UInt64.lt_iff_toNat_lt];omega
    rw [branch code h,if_neg end_,finish code h]
    exact and_comm
  | succ n ih =>
    have lt : i < x.words 2 := by rw [UInt64.lt_iff_toNat_lt];omega
    have inc := Matrix.advance lt
    have next : (x.words 2).toNat-(i+1).toNat = n := by omega
    have bound : Bounded (t.point d x i) := by
      intro lane use_
      obtain rfl := List.mem_singleton.mp use_
      exact (safe.read x.mem i lt).2.2.2
    obtain ⟨a,req,path⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.inputs (operands safe lt) h
    have after (v : IEEE.Raw d.inner.p) mid :
        Sees p policy oracle q code.call.cont (update (d := t.plan d) a v) x.mem mid res mem last ↔
          fold d host {x with mem:=write d x v} (i.toNat+1) n mid mem last ∧ res = .returned true (Matrix.reply d x) := by
      obtain ⟨b,enter,save⟩ := stored (policy := policy) (oracle := oracle) (st := mid) (res := res) (mem := mem) (last := last)
        code v (answered_head code req v) safe lt
      let y := {x with mem:=write d x v}
      have layer := ih (x := y) (s := b) (st := mid) (i := i+1) (reload safe _) next enter
      rw [inc,Matrix.same_reply d (x := y) (y := x) ⟨rfl,rfl⟩] at layer
      exact save.trans layer
    change Same p policy oracle q x.mem _ _ _ _ at path
    rw [branch code h,if_pos lt,same path]
    have at_ := called (policy := policy) (st := st) (res := res) (mem := mem) (last := last) code.call supplies bound req
    change Sees p policy oracle q code.call.call a x.mem st res mem last ↔
      ∃ v mid, operation d host x i.toNat st v mid ∧ Sees p policy oracle q code.call.cont (update (d := t.plan d) a v) x.mem mid res mem last at at_
    rw [at_]
    simp only [after]
    constructor
    · rintro ⟨v,mid,one,rest,ok⟩; exact ⟨⟨v,mid,one,rest⟩,ok⟩
    · rintro ⟨⟨v,mid,one,rest⟩,ok⟩; exact ⟨v,mid,one,rest,ok⟩

omit supplies in
private theorem same_fold (d : Map) (host : IEEE.Ambient.Formula.Host σ) (i n : Nat)
    (eq : x.views = y.views) (same : x.mem = y.mem) : fold d host x i n = fold d host y i n := by
  induction n generalizing x y i with
  | zero => simp [fold,same]
  | succ n ih =>
    have calc_ : operation d host x i = operation d host y i := by simp only [operation,head,term,same,eq]
    have next (v : IEEE.Raw d.inner.p) :
        fold d host {x with mem:=write d x v} (i+1) n = fold d host {y with mem:=write d y v} (i+1) n :=
      ih _ eq (by simp only [write,same,eq])
    simp only [fold,calc_,next]

theorem execution (prior : Service code.rows.cycle oracle host) (safe : Ready t d x) (start : x.row = 0) :
    Sees p policy oracle q 0 (entrySlots q (d.inner.arguments x)) x.mem st res mem last ↔
      Reference.Ambient.Region.Ordered.run d host x st mem last ∧ res = .returned true (Matrix.reply d x) := by
  let after := fun initial mid => fold d host {x with mem:=initial} 1 ((x.words 2).toNat-1) mid mem last ∧
    res = .returned true (Matrix.reply d x)
  have finish_ y a mid (eq : SameArgs x y) (running : State (d.inner.start y) q a d.inner.bound) :
      Sees p policy oracle q code.rows.no a y.mem mid res mem last ↔ after y.mem mid := by
    obtain ⟨t',ready,path⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.start
      (by simp [Safe,Rule.ready,Tail.point,Tail.plan,Input.word]) (initial running)
    change Same p policy oracle q y.mem _ _ _ _ at path
    rw [same path,postlude code supplies _ (compatible safe eq) rfl ready,←eq.words,←Matrix.same_reply d eq]
    rw [UInt64.toNat_one,same_fold d host 1 _ (x:=y) (y:={x with mem:=y.mem}) eq.views.symm rfl]
  rw [Matrix.followed code.rows prior after finish_ safe.source start]
  constructor
  · rintro ⟨m,mid,first,rest,ok⟩; exact ⟨⟨m,mid,first,rest⟩,ok⟩
  · rintro ⟨⟨m,mid,first,rest⟩,ok⟩; exact ⟨m,mid,first,rest,ok⟩

end ViveProofs.Arithmetic.Ambient.Region.Ordered
