-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Scan
import Vive.Core.Reference.Library.WordMap.Storage
import Vive.Core.Reference.Library.Body

/-! The sparse-clear worker takes each occupied slot exactly once. At the
    loop head the prefix is vacant, remaining is the exact count and the
    limit is the fixed backing width. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Clear.Sweep
open Machine
variable {t : Table}

private def code : List Instr :=
  [.step (.slen 3 0) 1 1,.step (.scap 4 0) 2 2,.step (.set 5 (.lit 0)) 3 3,
   .step (.cmp .eq (.reg 3) (.lit 0)) 10 4,
   .step (.sfind 1 0 (.reg 5) (.reg 4)) 5 5,.step (.stake 0 (.reg 1) 2) 6 10,
   .step (.drop 2) 7 7,.step (.bin .sub 3 (.reg 3) (.lit 1)) 8 8,
   .step (.bin .add 5 (.reg 1) (.lit 1)) 9 9,.jump 3,.ret true]

abbrev Certificate (proc : CheckedProc) := Body proc code 5
def certify? [DecidableEq Instr] (q : CheckedProc) := body? q code 5

def args (t : Table) := #[some t.storage]
def output (t : Table) := args (Table.blank t.width)
def budget (t : Table) := 7*t.len+5

private def slots (t : Table) (j : Option Value) (start : Nat) :=
  #[some t.storage,j,none,word t.len.toUInt64,word t.width.toUInt64,word start.toUInt64]

private theorem start (c : Certificate q) (t : Table) :
    exec p policy (fuel+3) (frame q (args t)) [] m = run p policy q m fuel 3 (slots t none 0) := by
  let a := #[some t.storage,none,none,word t.len.toUInt64,none,none]
  let b := a.set! 4 (word t.width.toUInt64)
  have read : readIndexed a 0 = .ok (t.len,t.buckets) := rfl
  have cap : runOp policy a m (.scap 4 0) = .ok ⟨true,b,m⟩ := by
    simp only [runOp,read,Table.buckets_size,bind,Except.bind,pure,Except.pure]; rfl
  rw [frame,entry_vacant_locals c.vacant]
  calc
    _ = run p policy q m (fuel+2) 1 a := step (ok := true) (c.site 0) rfl
    _ = run p policy q m (fuel+1) 2 b := step (c.site 1) cap
    _ = _ := step (ok := true) (c.site 2) rfl

private theorem scan (fit : t.width < 2^64) (st : i ≤ t.width) :
    runOp policy (slots t old i) m (.sfind 1 0 (.reg 5) (.reg 4)) =
      .ok ⟨true,slots t (word (t.first i).toUInt64) i,m⟩ := by
  let s := slots t old i
  have read : readIndexed s 0 = .ok (t.len,t.buckets) := rfl
  have first : readArg s (.reg 5) = .ok i.toUInt64 := rfl
  have last : readArg s (.reg 4) = .ok t.width.toUInt64 := rfl
  change runOp _ s _ _ = _
  simp only [runOp,read,first,last,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt st fit),
    bind,Except.bind,pure,Except.pure]
  rfl

private theorem consume (c : Certificate q) (fit : t.width < 2^64) (st : i ≤ t.width)
    (hit : t.at? (t.first i) = some x) :
    run p policy q m (fuel+7) 3 (slots t old i) =
      run p policy q m fuel 3 (slots (t.put (t.first i) none) (word (t.first i).toUInt64) (t.first i+1)) := by
  let j := t.first i
  let atPos := word j.toUInt64
  let next := t.put j none
  let s := slots t old i
  let found := slots t atPos i
  let dropped := found.set! 0 (some next.storage)
  let taken := dropped.set! 2 (some x.record)
  let counted := slots next atPos i
  let final := slots next atPos (j+1)
  have fresh : next.len + 1 = t.len := Table.erase_len hit
  have w : next.width = t.width := Table.put_width ..
  have nz : IR.Cmp.eq.eval t.len.toUInt64 0 = false := by
    simp [IR.Cmp.eval,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt t.len_le fit)]
    omega
  have test : runOp policy s m (.cmp .eq (.reg 3) (.lit 0)) = .ok ⟨false,s,m⟩ := by rw [←nz]; rfl
  have use_ : runOp policy found m (.stake 0 (.reg 1) 2) = .ok ⟨true,taken,m⟩ :=
    Table.take rfl rfl (Nat.lt_trans (Table.inside hit) fit) hit
  have dispose : runOp policy taken m (.drop 2) = .ok ⟨true,dropped,m⟩ := by
    change Except.ok (Effect.mk true dropped (release x.record m)) = _
    rw [Pair.trivial]
  have decrease : runOp policy dropped m (.bin .sub 3 (.reg 3) (.lit 1)) = .ok ⟨true,counted,m⟩ := by
    have val : t.len.toUInt64 - 1 = next.len.toUInt64 := by rw [←fresh]; simp
    unfold counted slots
    rw [w,←val]; rfl
  have inc : runOp policy counted m (.bin .add 5 (.reg 1) (.lit 1)) = .ok ⟨true,final,m⟩ := by
    unfold final slots
    rw [show (j+1).toUInt64 = j.toUInt64+1 by simp]; rfl
  calc
    _ = run p policy q m (fuel+6) 4 s := step (c.site 3) test
    _ = run p policy q m (fuel+5) 5 found := step (c.site 4) (scan fit st)
    _ = run p policy q m (fuel+4) 6 taken := step (c.site 5) use_
    _ = run p policy q m (fuel+3) 7 dropped := step (c.site 6) dispose
    _ = run p policy q m (fuel+2) 8 counted := step (c.site 7) decrease
    _ = run p policy q m (fuel+1) 9 final := step (c.site 8) inc
    _ = _ := jump (c.site 9)

private theorem loop (c : Certificate q) (fit : t.width < 2^64) (st : i ≤ t.width) (all : t.EmptyBefore i)
    (remaining : t.len = n) :
    Returns p policy (7*n+2) ⟨q,3,slots t old i⟩ m true (output t) m := by
  induction n generalizing t old i with
  | zero =>
    let s := slots t old i
    have test : runOp policy s m (.cmp .eq (.reg 3) (.lit 0)) = .ok ⟨true,s,m⟩ := by
      change Except.ok (Effect.mk (IR.Cmp.eq.eval t.len.toUInt64 0) s m) = _
      rw [remaining]; rfl
    refine ⟨s,(step (c.site 3) test).trans (ret (c.site 10)),?_⟩
    rw [output,←Table.blank_of_zero t remaining]; rfl
  | succ n ih =>
    obtain ⟨x,hit,_,prefix_⟩ := Table.found all (by omega)
    let j := t.first i
    let next := t.put j none
    have w : next.width = t.width := Table.put_width ..
    have le : j < t.width := Table.inside hit
    have length : next.len+1 = t.len := Table.erase_len hit
    have rest := ih (old := word j.toUInt64) (t := next) (i := j+1) (by omega) (by omega)
      (Table.advance prefix_ le) (by omega)
    rw [show output next = output t by simp [output,w]] at rest
    exact rest.before (consume c fit st hit)

theorem Certificate.sweeps (c : Certificate q) (fit : t.width < 2^64) :
    Returns p policy (budget t) (frame q (args t)) m true (output t) m := by
  have rest := loop (p := p) (policy := policy) (m := m) (old := none) c fit (Nat.zero_le _) (by simp [Table.EmptyBefore]) rfl
  exact rest.before (start c t)

end Clear.Sweep

end Vive.Core.Reference.Library.WordMap
