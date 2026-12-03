-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Region

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Insertion

open IndexedSort.Repair (flag)

variable {w : Window}

def fields (w : Window) (data : Storage) (lo hi : Nat) (testing : Bool) (signal : Option Value) :=
  w.childArgs data ++ #[reg lo,reg hi,word (flag testing),signal]

def args (v : Region w) (data : Storage) (testing : Bool) (signal : Option Value) :=
  fields w data (v.pos 0) (v.pos v.n) testing signal

private def entry (v : Region w) (data : Storage) (testing : Bool) (b : Bank) :=
  ((((w.child data b).set 4 (reg (v.pos 0))).set 5 (reg (v.pos v.n))).put 6 (flag testing)).set 7 none

private def state (v : Region w) (data : Storage) (testing : Bool) (i used : Nat) (b : Bank) :=
  ((((entry v data testing b).set 8 (reg (v.pos i))).set 9 (reg used)).set 12 none).set 15 none

private def inserting (v : Region w) (data : Storage) (testing : Bool) (i j used : Nat) (b : Bank) := (state v data testing i used b).set 10 (reg (v.pos j))

def result (v : Region w) (testing : Bool) (i j spent : Nat) (start : Storage) (m : Memory) : Post := fun ok out after =>
  ∃ status total last, after = m ∧ ok = status.ok ∧ out = args v last testing status.signal ∧ v.ready last ∧ (ok = false → w.mayRefuse) ∧
    Pass w.order v.n testing i j spent (v.read start) status (v.read last) total

private abbrev PC (g : Engine p) (pol : RunPolicy) := At p pol g.insertion.proc 19

variable {v : Region w} {testing : Bool} (g : Engine p) (a : g.Accepts w) {i : Nat} (range : i < v.n)

private def Next (g : Engine p) (pol : RunPolicy) (v : Region w) (testing : Bool) (i : Nat) (m : Memory) :=
  ∀ (t : Storage) (used : Nat), v.ready t → used < UInt64.size → ∀ b,
    PC g pol 6 m (state v t testing (i+1) used b) (result v testing (i+1) (i+1) used t m)

include range in
private theorem advance (next : Next g pol v testing i m) (ready : v.ready data) (budget : used < UInt64.size)
    (fits : ∀ k, k+1 = j → w.order.le (v.read data k) (v.read data j)) (b : Bank) :
    PC g pol 5 m (state v data testing i used b) (result v testing i j used data m) := by
  refine At.compute (g.insertion_.site 5) 8 (v.after i) rfl ?_
  apply At.weaken (At.rebase (next data used ready budget) rfl)
  rintro tag out t ⟨st,total,ys,mem,ok,fields,valid,allow,pass⟩
  exact ⟨st,total,ys,mem,ok,fields,valid,allow,.advance range fits pass⟩

private def moving (v : Region w) (data : Storage) (testing : Bool) (i k spent : Nat) (b : Bank) :=
  (inserting v data testing i (k+1) spent b).set 11 (reg (v.pos k))

include range in
private theorem interchange (ready : v.ready data) (pos : k+1 ≤ i) (budget : charge testing used < UInt64.size) (can : testing = true → used < credit i)
    (earlier : w.order.le (v.read data (k+1)) (v.read data k))
    (more : ∀ (t : Storage), v.ready t → charge testing used < UInt64.size → ∀ b,
      PC g pol 8 m (inserting v t testing i k (charge testing used) b) (result v testing i k (charge testing used) t m)) (b : Bank) :
    PC g pol 21 m (moving v data testing i k (charge testing used) b) (result v testing i (k+1) used data m) := by
  refine g.exchange (g.insertion_.site 21) ready.1 (i := v.pos (k+1)) (j := v.pos k)
    (v.member (by omega)) (v.member (by omega)) rfl (fun _ => rfl) ?_
  intro t live changed
  obtain ⟨valid,same⟩ := v.exchanged ready live changed
  refine At.write (g.insertion_.site 22) 10 (v.pos k).toUInt64 rfl (At.jump (g.insertion_.site 23) ?_)
  apply At.weaken (At.rebase (more t valid budget) rfl)
  rintro ok out last ⟨status,total,ys,mem,tag,fields,live,permit,pass⟩
  rw [same] at pass
  exact ⟨status,total,ys,mem,tag,fields,live,permit,.shift range pos earlier can pass⟩

include range in
private theorem shift (ready : v.ready data) (pos : k+1 ≤ i) (budget : used < UInt64.size)
    (earlier : w.order.le (v.read data (k+1)) (v.read data k))
    (more : ∀ (t : Storage), v.ready t → charge testing used < UInt64.size → ∀ b,
      PC g pol 8 m (inserting v t testing i k (charge testing used) b) (result v testing i k (charge testing used) t m)) (b : Bank) :
    PC g pol 13 m (moving v data testing i k used b) (result v testing i (k+1) used data m) := by
  have width := Nat.lt_trans range v.sized
  have bound := Credit.fits width
  cases testing
  · refine At.advance (g.insertion_.site 13) (ok := true) (after := m) (t := moving v data false i k used b) rfl ?_
    exact interchange g (testing := false) range ready pos budget (by simp) earlier more b
  refine At.advance (g.insertion_.site 13) (ok := false) (after := m) (t := moving v data true i k used b) rfl ?_
  refine At.compute (g.insertion_.site 14) 13 (v.distance i) rfl ?_
  obtain ⟨fuel,ran⟩ := Credit.budget (m := m) (pol := pol) g.tuning width
  refine At.call g.tuning.credit (g.insertion_.site 15) (·.set 15 (reg (credit i))) ran rfl (by exact Nat.le_refl 2)
    (restore_set (by simp) rfl) ?_
  refine At.write (g.insertion_.site 16) 14 (credit i).toUInt64 rfl ?_
  refine At.clear (g.insertion_.site 17) 15 rfl ?_
  refine At.lt (g.insertion_.site 18) budget bound rfl rfl ?_ ?_
  · intro can
    refine At.drop (g.insertion_.site 19) (credit i).toUInt64 rfl rfl ?_
    refine At.compute (g.insertion_.site 20) 9 (inc used) rfl ?_
    have next : charge true used < UInt64.size := by change used+1 < UInt64.size; omega
    exact At.rebase (interchange g range ready pos next (fun _ => can) earlier more) rfl
  · intro halt
    refine At.write (g.insertion_.site 28) 7 0 rfl ?_
    exact At.finish (g.insertion_.site 29) (args v data true (word 0)) rfl
      ⟨.stopped,used,data,rfl,rfl,rfl,ready,by simp,.stopped rfl range earlier (by omega)⟩

include a range in
private theorem inner (next : Next g pol v testing i m) {j used : Nat} {data : Storage} (pos : j ≤ i)
    (ready : v.ready data) (budget : used < UInt64.size) (b : Bank) :
    PC g pol 8 m (inserting v data testing i j used b) (result v testing i j used data m) := by
  have width := Nat.lt_trans range v.sized
  refine At.lt (g.insertion_.site 8) (i := v.pos 0) (j := v.pos j) (v.bound (by omega)) (v.bound (by omega)) rfl rfl ?_ ?_
  · intro positive
    cases j with
    | zero => omega
    | succ k =>
      refine At.compute (g.insertion_.site 9) 11 (v.prior k) rfl ?_
      refine a.compare (g.insertion_.site 10) ready.1 (i := v.pos (k+1)) (j := v.pos k)
        (v.member (by omega)) (v.member (by omega))
        rfl (fun _ => rfl) ?_ ?_
      · intro raw compare
        refine At.zero (g.insertion_.site 11) raw rfl ?_ ?_
        · intro earlier
          have compare := compare.lower earlier
          refine At.drop (g.insertion_.site 12) raw rfl rfl ?_
          have more := fun t (valid : v.ready t) (fit : charge testing used < UInt64.size) =>
            inner next (j := k) (by omega) valid fit
          exact At.rebase (shift g range ready pos budget compare more) rfl
        · intro later
          have compare := compare.right later
          refine At.drop (g.insertion_.site 24) raw rfl rfl (At.jump (g.insertion_.site 25) ?_)
          apply At.rebase (advance g range next ready budget ?_) rfl
          intro p eq
          have : p = k := by omega
          subst p
          exact compare
      · intro denied
        exact At.finish (g.insertion_.site 30) (args v data testing none) rfl ⟨.refused,used,data,rfl,rfl,rfl,ready,fun _ => denied,.refused range⟩
  · intro empty
    unfold Region.pos at empty
    exact At.rebase (advance g range next ready budget (by intro p h; omega)) rfl

include a in
private theorem loop {i : Nat} (fit : v.pos i < UInt64.size) (data : Storage) (used : Nat)
    (ready : v.ready data) (budget : used < UInt64.size) (b : Bank) :
    PC g pol 6 m (state v data testing i used b) (result v testing i i used data m) := by
  refine At.lt (g.insertion_.site 6) (j := v.pos v.n) fit v.limit rfl rfl ?_ ?_
  · intro lt
    have inside : i < v.n := by unfold Region.pos at lt; omega
    refine At.write (g.insertion_.site 7) 10 (v.pos i).toUInt64 rfl ?_
    have next : Next g pol v testing i m := loop (v.bound inside)
    exact inner g a inside next (Nat.le_refl _) ready budget b
  · intro high
    unfold Region.pos at high
    refine At.write (g.insertion_.site 26) 7 1 rfl ?_
    exact At.finish (g.insertion_.site 27) (args v data testing (word 1)) rfl
      ⟨.complete,used,data,rfl,rfl,rfl,ready,by simp,.done (by omega)⟩
termination_by v.n-i
decreasing_by omega

include a in
theorem run (safe : v.pos 1 < UInt64.size) (ready : v.ready data) :
    Produces p pol (Machine.frame g.insertion.proc (args v data testing none)) m (result v testing 1 1 0 data m) := by
  refine beginWorker g.insertion_ (n := 19) (s := entry v data testing Bank.empty) ?_ (by simp only [args,fields,Window.childArgs,Window.args,Array.toList_append]; rfl)
  refine At.write (g.insertion_.site 0) 16 (v.pos 0).toUInt64 rfl ?_
  refine At.write (g.insertion_.site 1) 17 (v.pos v.n).toUInt64 rfl ?_
  refine At.write (g.insertion_.site 2) 18 (flag testing) rfl ?_
  refine At.write (g.insertion_.site 3) 8 (v.pos 0).toUInt64 rfl ?_
  refine At.write (g.insertion_.site 4) 9 0 rfl ?_
  refine At.compute (g.insertion_.site 5) 8 (v.after 0) rfl ?_
  exact At.rebase (loop g a (i := 1) safe data 0 ready (by decide)) rfl

include a in
theorem pass {lo hi : Nat} (order : lo ≤ hi) (limit : hi ≤ w.n) (safe : lo+1 < UInt64.size)
    (valid : w.Valid xs) (probe : Bool) :
    ∃ fuel st ys, Returns p pol fuel (Machine.frame g.insertion.proc (fields w xs lo hi probe none)) m
      st.ok (fields w ys lo hi probe st.signal) m ∧ w.Valid ys ∧ (st = .refused → w.mayRefuse) ∧
        Repaired w.order lo hi probe (w.read xs) st (w.read ys) := by
  let v : Region w := ⟨xs,lo,hi-lo,by omega⟩
  have start : v.pos 0 = lo := Nat.zero_add _
  have stop : v.pos v.n = hi := Nat.sub_add_cancel order
  have first : v.pos 1 < UInt64.size := by change 1+lo < UInt64.size; omega
  obtain ⟨fuel,_,_,_,run_,status,total,ys,rfl,rfl,rfl,ready,deny,pass⟩ :=
    run (pol := pol) (m := m) (testing := probe) g a first ⟨valid,.refl⟩
  have edits : Edits lo hi (w.read xs) (w.read ys) := by
    have h := v.edits ready pass.moves
    rw [stop] at h
    exact h
  simp only [args,start,stop] at run_
  exact ⟨fuel,status,ys,run_,ready.1,fun fail => deny (fail ▸ rfl),Pass.repaired pass order edits⟩

include a in
theorem sorts {lo hi : Nat} (inside : lo < hi) (limit : hi ≤ w.n) (valid : w.Valid xs) :
    ∃ fuel ok ys, Returns p pol fuel (Machine.frame g.insertion.proc (fields w xs lo hi false none)) m ok
      (fields w ys lo hi false (if ok then word 1 else none)) m ∧ w.Valid ys ∧
      (ok = false → w.mayRefuse) ∧ ResultRange w.order lo hi (w.read xs) ok (w.read ys) := by
  have size := w.sized
  obtain ⟨fuel,st,ys,ran,live,deny,done⟩ := pass g a (Nat.le_of_lt inside) limit (by omega) valid false
  cases st with
  | stopped => have := done.stopped rfl; contradiction
  | refused => exact ⟨fuel,false,ys,ran,live,fun _ => deny rfl,done.edits,by simp⟩
  | complete => exact ⟨fuel,true,ys,ran,live,by simp,done.edits,fun _ => done.sorted rfl⟩

end Insertion

end ViveProofs.Libraries.Resident
