-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Probe
import Vive.Core.Reference.Library.Body

/-! The selected word-map candidate loop follows the cyclic probe to its
    cursor. Each occupied, nonmatching digest takes seven instructions. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Candidate
open Machine

private def code : List Instr :=
  [.step (.borrowCell 4 0 (.reg 3)) 1 8,
   .step (.scalar 5 (.project 4 ⟨true,[0]⟩)) 2 2,
   .step (.cmp .eq (.reg 5) (.reg 2)) 7 3,
   .step (.drop 4) 4 4,
   .step (.bin .add 6 (.reg 3) (.lit 1)) 5 5,
   .step (.bin .band 3 (.reg 6) (.reg 1)) 6 6,
   .jump 0, .ret true, .ret false]

abbrev Certificate (q : CheckedProc) := Body q code 2
def certify? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Certificate q)) := body? q code 2

private def bucket (p : Pair) := Value.reference p.record
def params (t : Table) (k : UInt64) (i : Nat) (p : Option Pair) : Slots :=
  #[some (.reference t.storage),word (mask t.width),word (digest k),word i.toUInt64,p.map bucket]

def args (t : Table) (k : UInt64) := params t k (home t.width k) none
def result (t : Table) (k : UInt64) := params t k (t.cursor k) ((t.get k).map (Pair.mk k))

variable {t : Table} {k : UInt64}

private def slots (t : Table) (k : UInt64) (i : Nat) (pair : Option Pair) (hash inc : Option Value) :=
  params t k i pair ++ #[hash,inc]

private theorem borrow (fit : i < 2^64) (pair : Option Pair) (atSlot : t.at? i = pair) :
    runOp policy (slots t k i none h inc) m (.borrowCell 4 0 (.reg 3)) =
      .ok ⟨pair.isSome,slots t k i pair h inc,m⟩ := by
  let s := slots t k i none h inc
  have pos : readArg s (.reg 3) = .ok i.toUInt64 := rfl
  have table : liveAt s 0 = .ok (.reference (.indexed t.len t.buckets)) := rfl
  change runOp _ s _ _ = _
  simp only [runOp,pos,table,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fit,
    Table.buckets_at,atSlot]
  cases pair <;> rfl

private theorem inspect (c : Certificate q) (atSlot : t.at? i = some x) (fit : i < 2^64) :
    run graph policy q m (fuel+3) 0 (slots t k i none h inc) =
      run graph policy q m fuel (if x.key = k then 7 else 3)
        (slots t k i x (word (digest x.key)) inc) := by
  have eq : IR.Cmp.eq.eval (digest x.key) (digest k) = decide (x.key = k) :=
    Bool.eq_iff_iff.mpr (by simp [IR.Cmp.eval,digest_eq])
  let s := slots t k i x (word (digest x.key)) inc
  calc
    _ = run graph policy q m (fuel+2) 1 (slots t k i x h inc) := step (c.site 0) (borrow fit _ atSlot)
    _ = run graph policy q m (fuel+1) 2 s := step (ok := true) (c.site 1) rfl
    _ = run graph policy q m fuel (if IR.Cmp.eq.eval (digest x.key) (digest k) then 7 else 3) s :=
      step (c.site 2) rfl
    _ = _ := by rw [eq]; simp only [decide_eq_true_eq]; rfl

private theorem skip (c : Certificate q) (layout : Layout t.width) (atSlot : t.at? i = some x)
    (miss : x.key ≠ k) :
    run graph policy q m (fuel+7) 0 (slots t k i none h inc) =
      run graph policy q m fuel 0 (slots t k (next t.width i) none (word (digest x.key)) (word (i.toUInt64+1))) := by
  let h' := word (digest x.key)
  let inc' := word (i.toUInt64+1)
  let s := slots t k i x h' inc
  let a := slots t k i none h' inc
  let b := slots t k i none h' inc'
  let d := slots t k (next t.width i) none h' inc'
  have lt := Table.inside atSlot
  have drop : runOp policy s m (.drop 4) = .ok ⟨true,a,m⟩ := by
    change Except.ok (Effect.mk true a (release (.reference x.record) m)) = _
    rw [release]
  have maskOp : runOp policy b m (.bin .band 3 (.reg 6) (.reg 1)) = .ok ⟨true,d,m⟩ := by
    change Except.ok (Effect.mk true (b.set! 3 (word ((i.toUInt64+1) &&& mask t.width))) m) = _
    rw [next_op layout lt]; rfl
  calc
    _ = run graph policy q m (fuel+4) 3 s := by rw [inspect c atSlot (Nat.lt_trans lt layout.fits),if_neg miss]
    _ = run graph policy q m (fuel+3) 4 a := step (c.site 3) drop
    _ = run graph policy q m (fuel+2) 5 b := step (ok := true) (c.site 4) rfl
    _ = run graph policy q m (fuel+1) 6 d := step (c.site 5) maskOp
    _ = _ := jump (c.site 6)

private theorem endProbe (c : Certificate q) (v : t.Valid) :
    Returns graph policy 4 ⟨q,0,slots t k (t.cursor k) none h inc⟩ m (t.get k).isSome (result t k) m := by
  have slot := v.terminal k
  have fit := v.cursor_fit k
  unfold result
  cases val : t.get k with
  | none =>
    rw [val] at slot
    let s := slots t k (t.cursor k) none h inc
    refine ⟨s,?_,rfl⟩
    calc
      _ = run graph policy q m 3 8 s := step (c.site 0) (borrow fit none slot)
      _ = _ := ret (c.site 8)
  | some value =>
    rw [val] at slot
    let x : Pair := ⟨k,value⟩
    let s := slots t k (t.cursor k) x (word (digest k)) inc
    refine ⟨s,?_,rfl⟩
    calc
      _ = run graph policy q m 1 7 s := by
        have e := inspect (graph := graph) (policy := policy) (m := m) (h := h) (inc := inc) (k := k)
          (x := x) (fuel := 1) c slot fit
        rw [if_pos (show x.key = k from rfl)] at e
        exact e
      _ = _ := ret (c.site 7)

private theorem loop (c : Certificate q) (v : t.Valid) (reach : d+n = t.depth k) :
    Returns graph policy (7*n+4) ⟨q,0,slots t k (t.pos k d) none h inc⟩ m
      (t.get k).isSome (result t k) m := by
  induction n generalizing d h inc with
  | zero => have : d = t.depth k := by omega
            rw [this]; exact endProbe c v
  | succ n ih =>
    obtain ⟨x,found,ne⟩ := Table.before (t := t) (k := k) (d := d) (by omega)
    let i := t.pos k d
    have lt := Table.inside found
    have inside := v.depth_lt (by omega) k
    have finish := ih (d := d+1) (h := word (digest x.key)) (inc := word (i.toUInt64+1)) (by omega)
    rw [←Table.pos_succ (k := k) (show d+1 < t.width by omega)] at finish
    exact finish.before (skip c v.layout found ne)

theorem Certificate.probe (c : Certificate q) (v : t.Valid) :
    Returns graph policy (7*t.depth k+4) (frame q (args t k)) m (t.get k).isSome (result t k) m := by
  rw [frame,entry_vacant_locals c.vacant]
  have h := loop (graph := graph) (policy := policy) (m := m) (d := 0) (h := none) (inc := none) c v
    (Nat.zero_add (t.depth k))
  rw [Table.start] at h
  exact h

end Candidate

end Vive.Core.Reference.Library.WordMap
