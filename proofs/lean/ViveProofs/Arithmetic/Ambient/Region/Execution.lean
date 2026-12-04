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
variable (code : Code d p q) (provides : Service code oracle host) (safe : Ready d x)

private theorem advance {i end_ : UInt64} (before : i < end_) : (i+1).toNat = i.toNat+1 := by
  have lt := UInt64.lt_iff_toNat_lt.mp before
  have hi := UInt64.toNat_lt end_
  rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]

def result (d : Plan) (x : Vive.Core.Reference.Ambient.Region.Input) (v : IEEE.Raw d.p) :=
  Machine.Stop.returned true (published d x v)

include provides safe in
private theorem run (n : Nat) (i : UInt64) (acc : IEEE.Raw d.p)
    (current : State ⟨x,i,acc⟩ q s d.invariant)
    (entered_ : x.word d.initial ≤ i) (remaining : (x.words d.limit).toNat - i.toNat = n) :
    Sees p policy oracle q code.head s x.mem st out endMem last ↔
      ∃ v, fold host d.p d.expression (d.samples x) i.toNat acc n st v last ∧ out = result d x v ∧ endMem = x.mem := by
  induction n generalizing s i acc st with
  | zero =>
    have no : ¬ i < x.words d.limit := by rw [UInt64.lt_iff_toNat_lt]; omega
    rw [branch code current,if_neg no,finish code current]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨_,⟨rfl,rfl⟩,rfl,rfl⟩
    · rintro ⟨_,⟨rfl,rfl⟩,rfl,rfl⟩
      exact ⟨rfl,rfl,rfl⟩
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
        ∃ y, fold host d.p d.expression (d.samples x) (i.toNat+1) v n mid y last ∧ out = result d x y ∧ endMem = x.mem := by
      obtain ⟨after,sent,posted⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.back commits (answered_state code req v)
      have reentry : State ⟨x,i+1,v⟩ q after d.invariant := advanced_state sent
      change Same p policy oracle q x.mem code.cont (update (d := d) t v) code.head after at posted
      rw [same posted,ih _ _ reentry ge more,plus]
    rw [branch code current,if_pos lt,same path,called code provides bounded req]
    change (∃ v mid, request pt host st v mid ∧ Sees p policy oracle q code.cont (update (d := d) t v) x.mem mid out endMem last) ↔ _
    simp only [back]
    constructor
    · rintro ⟨v,mid,first,y,tail,done,m⟩
      exact ⟨y,⟨v,mid,first,tail⟩,done,m⟩
    · rintro ⟨y,⟨v,mid,first,tail⟩,done,m⟩
      exact ⟨v,mid,first,y,tail,done,m⟩

include provides safe in
theorem execution :
    Sees p policy oracle q 0 (entrySlots q (d.arguments x)) x.mem st out endMem last ↔
      ∃ v, d.sum x host st v last ∧ out = result d x v ∧ endMem = x.mem := by
  obtain ⟨t,ready,first⟩ := walk (p := p) (policy := policy) (oracle := oracle) code.begin_ (prepare safe.seed) (entered code.aligned)
  change Same p policy oracle q x.mem 0 (entrySlots q (d.arguments x)) code.head t at first
  rw [same first]
  exact run code provides safe _ _ _ ready (by simp) rfl

include provides safe in
theorem invocation :
    (∃ ret, Provider.Execution p policy oracle (Machine.frame q (d.arguments x)) [] x.mem st ret endMem last ∧
      visible q.decl.args.length ret = out) ↔
    ∃ v, d.sum x host st v last ∧ out = result d x v ∧ endMem = x.mem :=
  execution code provides safe

end ViveProofs.Arithmetic.Ambient.Region
