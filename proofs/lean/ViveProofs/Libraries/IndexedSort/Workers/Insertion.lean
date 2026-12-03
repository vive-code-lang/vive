-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Calls
import ViveProofs.Libraries.IndexedSort.Model.Insertion

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

namespace Credit

variable (g : Tuning p)

private theorem scale : Returns p pol 2 (Machine.frame g.scale.proc #[none]) m true #[word 4] m := by
  have step_ : runOp pol #[none] m (.set 0 (.lit 4)) = .ok ⟨true,#[word 4],m⟩ := rfl
  have returned := (Library.step (g.scale_.site 0) step_).trans (Library.ret (p := p) (n := 0) (g.scale_.site 1))
  simp only [Machine.frame,entry_vacant_locals g.scale_.vacant]
  exact ⟨_,returned,rfl⟩

def args (i : Nat) (n : Option Value) : Slots := #[reg i,n]

private theorem shiftedFour (fit : i < UInt64.size) : i.toUInt64 >>> 4 = (i/16).toUInt64 := shifted fit 4 (by decide)

theorem fits (inside : i < UInt64.size) : credit i < UInt64.size := by
  change i < 2^64 at inside
  change 8+i/16 < 2^64
  omega

theorem budget (width : i < UInt64.size) :
    ∃ fuel, Returns p pol fuel (Machine.frame g.credit.proc (args i none)) m true (args i (reg (credit i))) m := by
  suffices h : Produces p pol (Machine.frame g.credit.proc (args i none)) m
      (fun b out t => b = true ∧ out = args i (reg (credit i)) ∧ t = m) by
    obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := h
    exact ⟨fuel,ran⟩
  refine Produces.start g.credit_ (s := Bank.empty.set 0 (reg i)) (n := 8) ?_ rfl
  refine At.write (g.credit_.site 0) 7 i.toUInt64 rfl ?_
  refine At.call g.scale (g.credit_.site 1) (·.put 3 4) (scale g) rfl (by exact Nat.le_refl 1) rfl ?_
  refine At.write (g.credit_.site 2) 2 4 rfl ?_
  refine At.clear (g.credit_.site 3) 3 rfl ?_
  refine At.write (g.credit_.site 4) 4 16 rfl ?_
  refine At.write (g.credit_.site 5) 5 8 rfl ?_
  refine At.compute (g.credit_.site 6) 6 (shiftedFour width) rfl ?_
  refine At.compute (g.credit_.site 7) 1 (add 8 (i/16)) rfl ?_
  exact At.finish (g.credit_.site 8) (args i (reg (credit i))) rfl ⟨rfl,rfl,rfl⟩

theorem threshold (width : i < UInt64.size) :
    ∃ fuel, Returns p pol fuel (Machine.frame g.leaf.proc #[reg i]) m (decide (i ≤ 16)) #[reg i] m := by
  suffices h : Produces p pol (Machine.frame g.leaf.proc #[reg i]) m
      (fun b out t => b = decide (i ≤ 16) ∧ out = #[reg i] ∧ t = m) by
    obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := h
    exact ⟨fuel,ran⟩
  refine Produces.start g.leaf_ (s := Bank.empty.set 0 (reg i)) (n := 5) ?_ rfl
  refine At.write (g.leaf_.site 0) 4 i.toUInt64 rfl ?_
  refine At.call g.scale (g.leaf_.site 1) (·.put 2 4) (scale g) rfl (by exact Nat.le_refl 1) rfl ?_
  refine At.write (g.leaf_.site 2) 1 4 rfl ?_
  refine At.clear (g.leaf_.site 3) 2 rfl ?_
  refine At.write (g.leaf_.site 4) 3 16 rfl ?_
  refine At.branch (g.leaf_.site 5) (i ≤ 16) ?_ ?_ ?_
  · rw [←Library.cmp_le width (b := 16) (by decide)]; rfl
  · intro hi
    exact At.finish (g.leaf_.site 6) #[reg i] rfl ⟨by simp [hi],rfl,rfl⟩
  · intro lo
    exact At.finish (g.leaf_.site 7) #[reg i] rfl ⟨by simp [lo],rfl,rfl⟩

theorem run (g : Kernel p q) (width : i < UInt64.size) :
    ∃ fuel, Returns p pol fuel (Machine.frame g.h.credit.proc (args i none)) m true (args i (reg (credit i))) m :=
  budget g.tuning width

theorem small (g : Kernel p q) (width : i < UInt64.size) :
    ∃ fuel, Returns p pol fuel (Machine.frame g.h.leaf.proc #[reg i]) m (decide (i ≤ 16)) #[reg i] m :=
  threshold g.tuning width

end Credit

section

def Exit.ok : Exit → Bool
  | .complete | .stopped => true
  | .refused => false

def Exit.signal : Exit → Option Value
  | .complete => word 1
  | .stopped => word 0
  | .refused => none

namespace Repair

def flag (testing : Bool) : UInt64 := if testing then 1 else 0

def args (v : View α) (testing : Bool) (signal : Option Value) : Slots := #[v.slot,reg (v.pos 0),reg (v.pos v.n),word (flag testing),signal]

private def entry (v : View α) (testing : Bool) (b : Bank) :=
  ((((b.set 0 v.slot).set 1 (reg (v.pos 0))).set 2 (reg (v.pos v.n))).put 3 (flag testing)).set 4 none

private def state (v : View α) (testing : Bool) (i used : Nat) (b : Bank) :=
  ((((entry v testing b).set 5 (reg (v.pos i))).set 6 (reg used)).set 9 none).set 12 none

private def inserting (v : View α) (testing : Bool) (i j used : Nat) (b : Bank) := (state v testing i used b).set 7 (reg (v.pos j))

def result (v : View α) (testing : Bool) (i j spent : Nat) (start : Memory) : Post := fun ok out last =>
  ∃ status total, ok = status.ok ∧ out = args v testing status.signal ∧ v.ready last ∧ (ok = false → v.mayRefuse) ∧
    Pass v.order v.n testing i j spent (v.read start) status (v.read last) total

private abbrev PC (g : Kernel p q) (pol : RunPolicy) := At p pol g.h.insertion.proc 16

variable {v : View α} {testing : Bool} (g : Kernel p q) (a : Access p pol g.h v) {i : Nat} (range : i < v.n)

private def Next (g : Kernel p q) (pol : RunPolicy) (v : View α) (testing : Bool) (i : Nat) :=
  ∀ (t : Memory) (used : Nat), v.ready t → used < UInt64.size → ∀ b,
    PC g pol 6 t (state v testing (i+1) used b) (result v testing (i+1) (i+1) used t)

include range in
private theorem advance (next : Next g pol v testing i) (ready : v.ready m) (budget : used < UInt64.size)
    (fits : ∀ k, k+1 = j → v.order.le (v.read m k) (v.read m j)) (b : Bank) :
    PC g pol 5 m (state v testing i used b) (result v testing i j used m) := by
  refine At.compute (g.insertion.site 5) 5 (v.after i) rfl ?_
  apply At.weaken (At.rebase (next m used ready budget) rfl)
  rintro tag out t ⟨st,total,ok,fields,valid,allow,pass⟩
  exact ⟨st,total,ok,fields,valid,allow,.advance range fits pass⟩

private def moving (v : View α) (testing : Bool) (i k spent : Nat) (b : Bank) :=
  (inserting v testing i (k+1) spent b).set 8 (reg (v.pos k))

include a range in
private theorem interchange (ready : v.ready m) (pos : k+1 ≤ i) (budget : charge testing used < UInt64.size) (can : testing = true → used < credit i)
    (earlier : v.order.le (v.read m (k+1)) (v.read m k))
    (more : ∀ (t : Memory), v.ready t → charge testing used < UInt64.size → ∀ b,
      PC g pol 8 t (inserting v testing i k (charge testing used) b) (result v testing i k (charge testing used) t)) (b : Bank) :
    PC g pol 21 m (moving v testing i k (charge testing used) b) (result v testing i (k+1) used m) := by
  refine a.exchange (g.insertion.site 21) ready (i := k+1) (j := k) (by omega) (by omega) rfl ?_ ?_
  · intro t valid same
    refine At.write (g.insertion.site 22) 7 (v.pos k).toUInt64 rfl (At.jump (g.insertion.site 23) ?_)
    apply At.weaken (At.rebase (more t valid budget) rfl)
    rintro ok out last ⟨status,total,tag,fields,live,permit,pass⟩
    rw [same] at pass
    exact ⟨status,total,tag,fields,live,permit,.shift range pos earlier can pass⟩
  · intro denied
    exact At.finish (g.insertion.site 30) (args v testing none) rfl ⟨.refused,used,rfl,rfl,ready,fun _ => denied,.refused range⟩

include a range in
private theorem shift (ready : v.ready m) (pos : k+1 ≤ i) (budget : used < UInt64.size)
    (earlier : v.order.le (v.read m (k+1)) (v.read m k))
    (more : ∀ (t : Memory), v.ready t → charge testing used < UInt64.size → ∀ b,
      PC g pol 8 t (inserting v testing i k (charge testing used) b) (result v testing i k (charge testing used) t)) (b : Bank) :
    PC g pol 13 m (moving v testing i k used b) (result v testing i (k+1) used m) := by
  have width := Nat.lt_trans range v.sized
  have bound := Credit.fits width
  cases testing
  · refine At.advance (g.insertion.site 13) (ok := true) (after := m) (t := moving v false i k used b) rfl ?_
    exact interchange g a (testing := false) range ready pos budget (by simp) earlier more b
  refine At.advance (g.insertion.site 13) (ok := false) (after := m) (t := moving v true i k used b) rfl ?_
  refine At.compute (g.insertion.site 14) 10 (v.distance i) rfl ?_
  obtain ⟨fuel,ran⟩ := Credit.run (m := m) (pol := pol) g width
  refine At.call g.h.credit (g.insertion.site 15) (·.set 12 (reg (credit i))) ran rfl (by exact Nat.le_refl 2)
    (restore_set (by simp) rfl) ?_
  refine At.write (g.insertion.site 16) 11 (credit i).toUInt64 rfl ?_
  refine At.clear (g.insertion.site 17) 12 rfl ?_
  refine At.lt (g.insertion.site 18) budget bound rfl rfl ?_ ?_
  · intro can
    refine At.drop (g.insertion.site 19) (credit i).toUInt64 rfl rfl ?_
    refine At.compute (g.insertion.site 20) 6 (inc used) rfl ?_
    have next : charge true used < UInt64.size := by change used+1 < UInt64.size; omega
    exact At.rebase (interchange g a range ready pos next (fun _ => can) earlier more) rfl
  · intro halt
    refine At.write (g.insertion.site 28) 4 0 rfl ?_
    exact At.finish (g.insertion.site 29) (args v true (word 0)) rfl
      ⟨.stopped,used,rfl,rfl,ready,by simp,.stopped rfl range earlier (by omega)⟩

include a range in
private theorem inner (next : Next g pol v testing i) {j used : Nat} {m : Memory} (pos : j ≤ i)
    (ready : v.ready m) (budget : used < UInt64.size) (b : Bank) :
    PC g pol 8 m (inserting v testing i j used b) (result v testing i j used m) := by
  have width := Nat.lt_trans range v.sized
  refine At.lt (g.insertion.site 8) (i := v.pos 0) (j := v.pos j) (v.bound (by omega)) (v.bound (by omega)) rfl rfl ?_ ?_
  · intro positive
    cases j with
    | zero => omega
    | succ k =>
      refine At.compute (g.insertion.site 9) 8 (v.prior k) rfl ?_
      refine a.compare (g.insertion.site 10) ready (i := k+1) (j := k) (by omega) (by omega)
        rfl (fun _ => rfl) ?_ ?_
      · intro raw compare
        refine At.zero (g.insertion.site 11) raw rfl ?_ ?_
        · intro earlier
          have compare := compare.lower earlier
          refine At.drop (g.insertion.site 12) raw rfl rfl ?_
          have more := fun t (valid : v.ready t) (fit : charge testing used < UInt64.size) =>
            inner next (j := k) (by omega) valid fit
          exact At.rebase (shift g a range ready pos budget compare more) rfl
        · intro later
          have compare := compare.right later
          refine At.drop (g.insertion.site 24) raw rfl rfl (At.jump (g.insertion.site 25) ?_)
          apply At.rebase (advance g range next ready budget ?_) rfl
          intro p eq
          have : p = k := by omega
          subst p
          exact compare
      · intro denied
        exact At.finish (g.insertion.site 30) (args v testing none) rfl ⟨.refused,used,rfl,rfl,ready,fun _ => denied,.refused range⟩
  · intro empty
    unfold View.pos at empty
    exact At.rebase (advance g range next ready budget (by intro p h; omega)) rfl

include a in
private theorem loop {i : Nat} (fit : v.pos i < UInt64.size) (m : Memory) (used : Nat)
    (ready : v.ready m) (budget : used < UInt64.size) (b : Bank) :
    PC g pol 6 m (state v testing i used b) (result v testing i i used m) := by
  refine At.lt (g.insertion.site 6) (j := v.pos v.n) fit v.limit rfl rfl ?_ ?_
  · intro lt
    have inside : i < v.n := by unfold View.pos at lt; omega
    refine At.write (g.insertion.site 7) 7 (v.pos i).toUInt64 rfl ?_
    have next : Next g pol v testing i := loop (v.bound inside)
    exact inner g a inside next (Nat.le_refl _) ready budget b
  · intro high
    unfold View.pos at high
    refine At.write (g.insertion.site 26) 4 1 rfl ?_
    exact At.finish (g.insertion.site 27) (args v testing (word 1)) rfl
      ⟨.complete,used,rfl,rfl,ready,by simp,.done (by omega)⟩
termination_by v.n-i
decreasing_by omega

include a in
theorem run (safe : v.pos 1 < UInt64.size) (ready : v.ready m) :
    Produces p pol (Machine.frame g.h.insertion.proc (args v testing none)) m (result v testing 1 1 0 m) := by
  refine Produces.start g.insertion (n := 16) (s := entry v testing Bank.empty) ?_ rfl
  refine At.write (g.insertion.site 0) 13 (v.pos 0).toUInt64 rfl ?_
  refine At.write (g.insertion.site 1) 14 (v.pos v.n).toUInt64 rfl ?_
  refine At.write (g.insertion.site 2) 15 (flag testing) rfl ?_
  refine At.write (g.insertion.site 3) 5 (v.pos 0).toUInt64 rfl ?_
  refine At.write (g.insertion.site 4) 6 0 rfl ?_
  refine At.compute (g.insertion.site 5) 5 (v.after 0) rfl ?_
  exact At.rebase (loop g a (i := 1) safe m 0 ready (by decide)) rfl

end Repair

end

end ViveProofs.Libraries.IndexedSort
