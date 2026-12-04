-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Boundary

/-!
# Core execution of a guarded arithmetic reduction

Walk the selected procedure from its actual entry, across each
provider call and back edge, to the actual return instruction.
Its completed caller-visible executions are precisely the
mathematical reduction outcomes. Each such execution succeeds,
preserves its memory, and publishes only the declared output.
-/

namespace ViveProofs.Arithmetic.Ambient.Region

open Vive Core Reference
open Vive.Core.Reference.Ambient.Region
open IEEE.Ambient.Reduction (fold)
variable {d : Plan} {p : Checked} {q : CheckedProc} {x : Vive.Core.Reference.Ambient.Region.Input}
variable {policy : RunPolicy} {oracle : Provider.Oracle σ} {host : IEEE.Ambient.Formula.Host σ}
variable (code : Code d p q) (provides : Service code.toCycle oracle host) (safe : Ready d x)

private theorem advance {i end_ : UInt64} (before : i < end_) : (i+1).toNat = i.toNat+1 := by
  have lt := UInt64.lt_iff_toNat_lt.mp before
  have hi := UInt64.toNat_lt end_
  rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]

def result (d : Plan) (x : Vive.Core.Reference.Ambient.Region.Input) (v : IEEE.Raw d.p) :=
  Machine.Stop.returned true (published d x v)

include safe in
theorem cycleRun (code : Cycle d p q) (provides : Service code oracle host)
    (after : IEEE.Raw d.p → σ → Prop)
    (exit_ : ∀ i v a h, State ⟨x,i,v⟩ q a d.invariant → (Sees p policy oracle q code.done a x.mem h out endMem last ↔ after v h))
    (n : Nat) (i : UInt64) (acc : IEEE.Raw d.p)
    (current : State ⟨x,i,acc⟩ q s d.invariant)
    (entered_ : x.word d.initial ≤ i) (remaining : (x.words d.limit).toNat - i.toNat = n) :
    Sees p policy oracle q code.head s x.mem st out endMem last ↔
      ∃ v final, fold host d.p d.expression (d.samples x) i.toNat acc n st v final ∧ after v final := by
  induction n generalizing s i acc st with
  | zero =>
    have no : ¬ i < x.words d.limit := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [branch code current,if_neg no,exit_ _ _ _ _ current]
    constructor
    · intro done; exact ⟨acc,st,⟨rfl,rfl⟩,done⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,done⟩; exact done
  | succ n ih =>
    have lt : i < x.words d.limit := by rw [UInt64.lt_iff_toNat_lt]; omega
    have plus := advance lt
    have more : (x.words d.limit).toNat - (i+1).toNat = n := by omega
    have ge : x.word d.initial ≤ i+1 := by rw [UInt64.le_iff_toNat_le] at entered_ ⊢; omega
    let pt : Point d := ⟨x,i,acc⟩
    have bounded : Bounded pt := fun lane use_ => (safe.read i entered_ lt lane use_).2.2.2
    obtain ⟨t,req,path⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.reads (loads safe entered_ lt) current
    have back (v : IEEE.Raw d.p) (mid : σ) :
        Sees p policy oracle q code.cont (update (d := d) t v) x.mem mid out endMem last ↔
        ∃ y final, fold host d.p d.expression (d.samples x) (i.toNat+1) v n mid y final ∧ after y final := by
      obtain ⟨after,sent,posted⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.back commits (answered_state code.toServiceCall req v)
      have reentry : State ⟨x,i+1,v⟩ q after d.invariant := advanced_state sent
      change Same p policy oracle q x.mem code.cont (update (d := d) t v) code.head after at posted
      rw [same posted,ih _ _ reentry ge more,plus]
    rw [branch code current,if_pos lt,same path,called code.toServiceCall provides bounded req]
    change (∃ v mid, request pt host st v mid ∧ Sees p policy oracle q code.cont (update (d := d) t v) x.mem mid out endMem last) ↔ _
    simp only [back]
    constructor
    · rintro ⟨v,mid,first,y,final,tail,done⟩
      exact ⟨y,final,⟨v,mid,first,tail⟩,done⟩
    · rintro ⟨y,final,⟨v,mid,first,tail⟩,done⟩
      exact ⟨v,mid,first,y,final,tail,done⟩

include provides safe in
theorem execution :
    Sees p policy oracle q 0 (entrySlots q (d.arguments x)) x.mem st out endMem last ↔
      ∃ v, d.sum x host st v last ∧ out = result d x v ∧ endMem = x.mem := by
  obtain ⟨t,ready,first⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.begin_ (prepare safe.seed) (entered code.aligned)
  change Same p policy oracle q x.mem 0 (entrySlots q (d.arguments x)) code.head t at first
  rw [same first]
  let after := fun v mid => out = result d x v ∧ endMem = x.mem ∧ last = mid
  have eq := cycleRun (policy := policy) (st := st) safe code.toCycle provides after (fun _ _ _ _ h => finish h code)
    _ _ _ ready (by simp) rfl
  change Sees p policy oracle q code.head t x.mem st out endMem last ↔ ∃ v mid, d.sum x host st v mid ∧ after v mid at eq
  rw [eq]
  constructor
  · rintro ⟨v,_,h,done,m_,rfl⟩; exact ⟨v,h,done,m_⟩
  · rintro ⟨v,h,done,m_⟩; exact ⟨v,last,h,done,m_,rfl⟩

include provides safe in
theorem invocation :
    (∃ ret, Provider.Execution p policy oracle (Machine.frame q (d.arguments x)) [] x.mem st ret endMem last ∧
      visible q.decl.args.length ret = out) ↔
    ∃ v, d.sum x host st v last ∧ out = result d x v ∧ endMem = x.mem :=
  execution code provides safe

end ViveProofs.Arithmetic.Ambient.Region
