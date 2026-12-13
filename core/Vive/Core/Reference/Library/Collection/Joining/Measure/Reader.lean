-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Measure.Loop

/-! The private sizing procedure returns the mathematical
    joined length exactly when it fits in a word. Both exits
    preserve the input descriptors and the allocation ledger. -/
namespace Vive.Core.Reference.Library.Collection.Joining.Measure

variable {r : Measure} {p : Checked} {q : CheckedProc} (b : Shape q)
local notation "m" => r.src.mem
local notation "go" => run p r.src.policy q m
local notation "op" => runOp r.src.policy
def measured (r : Measure) := r.start (val r.count)
def gaps (r : Measure) := r.start (val r.count) (val r.extra)
def tested (r : Measure) := r.start (val r.count) (val r.extra) (word r.high)
def calculated (r : Measure) := r.start (val r.count) (val r.extra) (word r.high) (val r.overhead)
private theorem length_ : op r.start m (.len 3 0)=.ok ⟨true,r.measured,m⟩ := by
  unfold measured count Rows.len; rw [r.src.count];rfl
private theorem zero : op r.measured m (.cmp .eq (.reg 3) (.lit 0))=.ok ⟨decide (r.count=0),r.measured,m⟩ := by
  rw [←equal r.src.small (by decide : 0<2^64)]
  rfl
private theorem less (nz : r.count≠0) : op r.measured m (.bin .sub 5 (.reg 3) (.lit 1))=.ok ⟨true,r.gaps,m⟩ := by
  have eq : r.count.toUInt64-1=r.extra.toUInt64 := word_sub (a:=r.count) (b:=1) (by omega)
  unfold gaps val;rw [←eq];rfl
private theorem high_ : op r.gaps m (.bin .mulHi 6 (.reg 5) (.reg 1))=.ok ⟨true,r.tested,m⟩ := rfl
private theorem valid : op r.tested m (.cmp .eq (.reg 6) (.lit 0))=.ok ⟨decide (r.overhead<2^64),r.tested,m⟩ := by
  rw [←r.high_zero];rfl
private theorem determine : op r.tested m (.bin .mul 4 (.reg 5) (.reg 1))=.ok ⟨true,r.calculated,m⟩ := by
  unfold calculated val;rw [←r.mult];rfl
private theorem init : op r.calculated m (.set 7 (.lit 0))=.ok ⟨true,r.work 0 r.overhead none none,m⟩ := rfl
include b
private theorem begin_ :
    Machine.exec p r.src.policy (n+2) (Machine.frame q (r.args none)) [] m=
      go n (if r.count=0 then 2 else 4) r.measured := by
  rw [Machine.frame,entry_vacant_locals b.vacant]
  change go (n+2) 0 r.start=_
  rw [step (b.site 0) length_,if_pos rfl,step (b.site 1) zero];simp only [decide_eq_true_eq]
private theorem empty (h : r.count=0) :
    Returns p r.src.policy 4 (Machine.frame q (r.args none)) m r.okay (r.args r.out) m := by
  have entries : r.src.entries=[] := List.length_eq_zero_iff.mp h
  have t : r.total=0 := by simp [total,overhead,extra,h,entries,weight]
  have ok : r.okay=true := by simp [okay,t]
  rw [out,ok,if_pos rfl,t]
  let v := r.measured.set! 2 (word 0)
  have done : Returns p r.src.policy 1 ⟨q,3,v⟩ m true (r.args (word 0)) m := ⟨_,ret (b.site 3),rfl⟩
  have put_ : op r.measured m (.set 2 (.lit 0))=.ok ⟨true,v,m⟩ := rfl
  have first := begin_ (p:=p) (r:=r) (n:=2) b
  rw [if_pos h] at first
  exact done.before (first.trans (step (b.site 2) put_))
private theorem product (nz : r.count≠0) :
    Machine.exec p r.src.policy (n+5) (Machine.frame q (r.args none)) [] m=
      go n (if r.overhead<2^64 then 7 else 20) r.tested := by
  rw [begin_ b,if_neg nz,step (b.site 4) (less nz),if_pos rfl,step (b.site 5) high_,if_pos rfl,step (b.site 6) valid]
  simp
private theorem prepared (nz : r.count≠0) (h : r.overhead<2^64) :
    Machine.exec p r.src.policy (n+7) (Machine.frame q (r.args none)) [] m=go n 9 (r.work 0 r.overhead none none) := by
  rw [product b nz,if_pos h]
  exact (step (b.site 7) determine).trans (step (b.site 8) init)
def make : Adapter.Implementation spec p q where
  cost := ⟨10,9⟩
  executes r := by
    change Returns p r.src.policy (10+9*r.count) _ _ r.okay (r.args r.out) _
    by_cases nz : r.count=0
    · exact (empty b nz).extend (by omega)
    by_cases h : r.overhead<2^64
    · have run := scan (p:=p) (i:=0) (l:=none) (z:=none) b r.src.entries rfl (Nat.zero_le _) rfl h
      exact (run.before (prepared b nz h)).extend (by change (3+9*r.count)+7≤_; omega)
    · have no : r.okay=false := decide_eq_false (by unfold total;omega)
      rw [out,no]
      have trip := product (p:=p) (n:=1) b nz
      rw [if_neg h] at trip
      have done : Returns p r.src.policy 1 ⟨q,20,r.tested⟩ r.src.mem false (r.args none) r.src.mem := ⟨_,ret (b.site 20),rfl⟩
      exact (done.before trip).extend (by omega)
omit b
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (body? q code 8).map fun s=>make (p:=p) s.down
abbrev Worker (p : Checked) := Library.Worker p (Adapter.Implementation spec p)
end Vive.Core.Reference.Library.Collection.Joining.Measure
