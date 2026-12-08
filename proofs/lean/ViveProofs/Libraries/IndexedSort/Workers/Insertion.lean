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
  refine Produces.start g.credit_ (s := Bank.empty.set 0 (reg i)) (n := 7) ?_ rfl
  refine At.write (g.credit_.site 0) 6 i.toUInt64 rfl ?_
  refine At.call g.scale (g.credit_.site 1) (·.put 2 4) (scale g) rfl (by exact Nat.le_refl 1) rfl ?_
  refine At.write (g.credit_.site 2) 3 16 rfl ?_
  refine At.write (g.credit_.site 3) 4 8 rfl ?_
  refine At.compute (g.credit_.site 4) 5 (shiftedFour width) rfl ?_
  refine At.compute (g.credit_.site 5) 1 (add 8 (i/16)) rfl ?_
  exact At.finish (g.credit_.site 6) (args i (reg (credit i))) rfl ⟨rfl,rfl,rfl⟩

theorem threshold (width : i < UInt64.size) :
    ∃ fuel, Returns p pol fuel (Machine.frame g.leaf.proc #[reg i]) m (decide (i ≤ 16)) #[reg i] m := by
  suffices h : Produces p pol (Machine.frame g.leaf.proc #[reg i]) m
      (fun b out t => b = decide (i ≤ 16) ∧ out = #[reg i] ∧ t = m) by
    obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := h
    exact ⟨fuel,ran⟩
  refine Produces.start g.leaf_ (s := Bank.empty.set 0 (reg i)) (n := 4) ?_ rfl
  refine At.write (g.leaf_.site 0) 3 i.toUInt64 rfl ?_
  refine At.call g.scale (g.leaf_.site 1) (·.put 1 4) (scale g) rfl (by exact Nat.le_refl 1) rfl ?_
  refine At.write (g.leaf_.site 2) 2 16 rfl ?_
  refine At.branch (g.leaf_.site 3) (i ≤ 16) ?_ ?_ ?_
  · rw [←Library.cmp_le width (b := 16) (by decide)]; rfl
  · intro hi
    exact At.finish (g.leaf_.site 4) #[reg i] rfl ⟨by simp [hi],rfl,rfl⟩
  · intro lo
    exact At.finish (g.leaf_.site 5) #[reg i] rfl ⟨by simp [lo],rfl,rfl⟩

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
  ((entry v testing b).set 5 (reg used)).set 6 (reg (v.pos i))

private def loaded (v : View α) (testing : Bool) (i used : Nat) (key : Value) (b : Bank) :=
  (state v testing i used b).set 7 (some key)

private def inserting (h : Helpers p) (v : View α) (testing : Bool) (i j used : Nat) (key : Value) (b : Bank) :=
  ((loaded v testing i used key b).set 10 (reg (allowance h.shape.plain i))).set 12 (reg (v.pos j))

private def moving (h : Helpers p) (v : View α) (testing : Bool) (i k used : Nat) (key prior : Value) (b : Bank) :=
  ((inserting h v testing i (k+1) used key b).set 13 (reg (v.pos k))).set 14 (some prior)

def result (h : Helpers p) (v : View α) (testing : Bool) (i j spent : Nat) (start : Memory) : Post := fun ok out last =>
  ∃ status total, ok = status.ok ∧ out = args v testing status.signal ∧ v.ready last ∧ (ok = false → v.mayRefuse) ∧
    Pass h.shape.plain v.order v.n testing i j spent (v.read start) status (v.read last) total

private abbrev PC (g : Kernel p q) (pol : RunPolicy) := At p pol g.h.insertion.proc 18

variable {v : View α} {testing : Bool} (g : Kernel p q) (a : Access p pol g.h v) {i : Nat} (range : i < v.n)

private def Next (g : Kernel p q) (pol : RunPolicy) (v : View α) (testing : Bool) (i : Nat) :=
  ∀ (t : Memory) (used : Nat), v.ready t → used < UInt64.size → ∀ b,
    PC g pol 2 t (state v testing (i+1) used b) (result g.h v testing (i+1) (i+1) used t)

include range in
private theorem advance (next : Next g pol v testing i) (ready : v.ready m) (budget : used < UInt64.size)
    (fits : ∀ k, k+1 = j → v.order.le (v.read m k) (v.read m j)) (b : Bank) :
    PC g pol 31 m (state v testing i used b) (result g.h v testing i j used m) := by
  refine At.compute (g.insertion.site 31) 6 (v.after i) rfl (At.jump (g.insertion.site 32) ?_)
  apply At.weaken (At.rebase (next m used ready budget) rfl)
  rintro tag out t ⟨st,total,ok,fields,valid,allow,pass⟩
  exact ⟨st,total,ok,fields,valid,allow,.advance range fits pass⟩

private def Continue (g : Kernel p q) (pol : RunPolicy) (v : View α) (testing : Bool) (i j used : Nat) (key : Value) :=
  ∀ (t : Memory), v.ready t → used < UInt64.size → v.get g.h t j = some key → ∀ b,
    PC g pol 13 t (inserting g.h v testing i j used key b) (result g.h v testing i j used t)

include a range in
private theorem interchange (ready : v.ready m) (pos : k+1 ≤ i) (budget : charge testing used < UInt64.size)
    (can : testing = true → used < allowance g.h.shape.plain i)
    (earlier : v.order.le (v.read m (k+1)) (v.read m k))
    (hx : v.get g.h m (k+1) = some key) (hy : v.get g.h m k = some prior)
    (more : Continue g pol v testing i k (charge testing used) key) (b : Bank) :
    PC g pol 26 m (moving g.h v testing i k used key prior b) (result g.h v testing i (k+1) used m) := by
  have count : used.toUInt64 + flag testing = (charge testing used).toUInt64 := by
    cases testing
    · simp [flag,charge]
    · exact inc used
  refine At.compute (g.insertion.site 26) 5 count rfl ?_
  have left : k+1 < v.n := by omega
  have right : k < v.n := by omega
  refine At.store (v.window g.h) (g.insertion.site 27) (value := prior) rfl rfl rfl (a.index left) a.sized ?_
  refine At.store (v.window g.h) (g.insertion.site 28) (value := key) rfl rfl rfl (a.index right) a.sized ?_
  obtain ⟨valid,same,kept⟩ := a.writePair ready left right hx hy
  refine At.write (g.insertion.site 29) 12 (v.pos k).toUInt64 rfl (At.jump (g.insertion.site 30) ?_)
  apply At.weaken (At.rebase (more _ valid budget kept) rfl)
  rintro ok out last ⟨status,total,tag,fields,live,permit,pass⟩
  rw [same] at pass
  exact ⟨status,total,tag,fields,live,permit,.shift range pos earlier can pass⟩

include a range in
private theorem shift (ready : v.ready m) (pos : k+1 ≤ i) (budget : used < UInt64.size)
    (earlier : v.order.le (v.read m (k+1)) (v.read m k))
    (hx : v.get g.h m (k+1) = some key) (hy : v.get g.h m k = some prior)
    (more : Continue g pol v testing i k (charge testing used) key) (b : Bank) :
    PC g pol 22 m (moving g.h v testing i k used key prior b) (result g.h v testing i (k+1) used m) := by
  have bound : allowance g.h.shape.plain i < UInt64.size := by
    unfold allowance; split
    · exact Nat.lt_of_le_of_lt range v.sized
    · exact Credit.fits (Nat.lt_trans range v.sized)
  cases testing
  · refine At.test (g.insertion.site 22) true rfl ?_
    exact interchange g a (testing := false) range ready pos budget (by simp) earlier hx hy more b
  refine At.test (g.insertion.site 22) false rfl ?_
  refine At.branch (g.insertion.site 23) (allowance g.h.shape.plain i ≤ used) ?_ ?_ ?_
  · rw [←Library.cmp_le bound budget]; rfl
  · intro halt
    refine At.write (g.insertion.site 24) 4 0 rfl ?_
    exact At.finish (g.insertion.site 25) (args v true (word 0)) rfl
      ⟨.stopped,used,rfl,rfl,ready,by simp,.stopped rfl range earlier halt⟩
  · intro can
    have next : charge true used < UInt64.size := by change used+1 < UInt64.size; omega
    exact interchange g a (testing := true) range ready pos next (by omega) earlier hx hy more b

include a range in
private theorem inner (next : Next g pol v testing i) {j used : Nat} {m : Memory} (pos : j ≤ i)
    (ready : v.ready m) (budget : used < UInt64.size) (hx : v.get g.h m j = some key) (b : Bank) :
    PC g pol 13 m (inserting g.h v testing i j used key b) (result g.h v testing i j used m) := by
  refine At.comparePos v (g.insertion.site 13) (i := 0) (j := j) (by omega) (by omega) rfl rfl ?_ ?_
  · intro inside
    cases j with
    | zero => omega
    | succ k =>
      refine At.compute (g.insertion.site 14) 13 (v.prior k) rfl ?_
      have left : k < v.n := by omega
      refine At.load (v.window g.h) (g.insertion.site 15) rfl rfl (fun _ => rfl) (a.index left) a.sized ?_ ?_
      · intro prior hy
        refine At.borrow (g.insertion.site 16) key rfl ?_
        refine At.borrow (g.insertion.site 17) prior rfl ?_
        refine At.write (g.insertion.site 18) 17 1 rfl ?_
        obtain ⟨fuel,r,ran,compare⟩ := a.compareKeys hx hy
        refine At.call g.h.reference (g.insertion.site 19) (·.put 17 r) ran rfl (by exact Nat.le_refl 3)
          (restore_set (by simp) rfl) ?_
        refine At.endLoans (g.insertion.site 36) rfl (At.jump (g.insertion.site 37) ?_)
        refine At.zero (g.insertion.site 20) r rfl ?_ ?_
        · intro earlier
          have more : Continue g pol v testing i k (charge testing used) key :=
            fun t valid fit kept => inner next (j := k) (by omega) valid fit kept
          exact At.rebase (shift g a range ready pos budget (compare.lower earlier) hx hy more) rfl
        · intro later
          refine At.jump (g.insertion.site 21) ?_
          apply At.rebase (advance g range next ready budget ?_) rfl
          intro p eq
          have : p = k := by omega
          subst p
          exact compare.right later
      · intro bad
        exact At.finish (g.insertion.site 35) (args v testing none) rfl
          ⟨.refused,used,rfl,rfl,ready,fun _ => a.refuse ready left bad,.refused range⟩
  · intro empty
    exact At.rebase (advance g range next ready budget (by intro p h; omega)) rfl

include range in
private theorem grant (more : ∀ b, PC g pol 13 m (inserting g.h v testing i i used key b) P) (b : Bank) :
    PC g pol 4 m (loaded v testing i used key b) P := by
  refine At.compute (g.insertion.site 4) 8 (v.distance i) rfl ?_
  by_cases plain : g.h.shape.plain = true
  · refine At.write (g.insertion.site 5) 9 1 (by rw [plain]; rfl) ?_
    refine At.test (g.insertion.site 6) false rfl ?_
    have sum : i.toUInt64 + 1 = (allowance g.h.shape.plain i).toUInt64 := by rw [allowance,if_pos plain,inc]
    refine At.compute (g.insertion.site 7) 10 sum rfl (At.jump (g.insertion.site 8) ?_)
    refine At.write (g.insertion.site 12) 12 (v.pos i).toUInt64 rfl ?_
    exact At.rebase more rfl
  · refine At.write (g.insertion.site 5) 9 0 (by rw [if_neg plain]; rfl) ?_
    refine At.test (g.insertion.site 6) true rfl ?_
    obtain ⟨fuel,ran⟩ := Credit.run (m := m) (pol := pol) g (Nat.lt_trans range v.sized)
    refine At.clear (g.insertion.site 9) 11 rfl ?_
    refine At.call g.h.credit (g.insertion.site 10) (·.set 11 (reg (credit i))) ran rfl (by exact Nat.le_refl 2)
      (restore_set (by simp) rfl) ?_
    refine At.write (g.insertion.site 11) 10 (allowance g.h.shape.plain i).toUInt64 (by rw [allowance,if_neg plain]; rfl) ?_
    refine At.write (g.insertion.site 12) 12 (v.pos i).toUInt64 rfl ?_
    exact At.rebase more rfl

include a in
private theorem loop {i : Nat} (fit : v.pos i < UInt64.size) (m : Memory) (used : Nat)
    (ready : v.ready m) (budget : used < UInt64.size) (b : Bank) :
    PC g pol 2 m (state v testing i used b) (result g.h v testing i i used m) := by
  refine At.lt (g.insertion.site 2) (j := v.pos v.n) fit v.limit rfl rfl ?_ ?_
  · intro lt
    have inside : i < v.n := by unfold View.pos at lt; omega
    refine At.load (v.window g.h) (g.insertion.site 3) rfl rfl (fun _ => rfl) (a.index inside) a.sized ?_ ?_
    · intro key hx
      have next : Next g pol v testing i := loop (v.bound inside)
      exact grant g inside (inner g a inside next (Nat.le_refl _) ready budget hx) b
    · intro bad
      exact At.finish (g.insertion.site 35) (args v testing none) rfl
        ⟨.refused,used,rfl,rfl,ready,fun _ => a.refuse ready inside bad,.refused inside⟩
  · intro high
    unfold View.pos at high
    refine At.write (g.insertion.site 33) 4 1 rfl ?_
    exact At.finish (g.insertion.site 34) (args v testing (word 1)) rfl
      ⟨.complete,used,rfl,rfl,ready,by simp,.done (by omega)⟩
termination_by v.n-i
decreasing_by omega

include a in
theorem run (safe : v.pos 1 < UInt64.size) (ready : v.ready m) :
    Produces p pol (Machine.frame g.h.insertion.proc (args v testing none)) m (result g.h v testing 1 1 0 m) := by
  refine Produces.start g.insertion (n := 18) (s := entry v testing Bank.empty) ?_ rfl
  refine At.write (g.insertion.site 0) 5 0 rfl ?_
  refine At.compute (g.insertion.site 1) 6 (v.after 0) rfl ?_
  exact At.rebase (loop g a (i := 1) safe m 0 ready (by decide)) rfl

end Repair
end
end ViveProofs.Libraries.IndexedSort
