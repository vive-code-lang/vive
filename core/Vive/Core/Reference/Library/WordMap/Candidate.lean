-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Home

/-! Follow a word probe to its first empty or matching bucket.
    The digest identifies a word uniquely, so every earlier occupied
    bucket advances the cursor without a key comparison. Each physical
    bucket carries an arbitrary payload selected by its pair. -/
namespace Vive.Core.Reference.Library.WordMap.Candidate
open Machine
variable {t : Table} {k : UInt64} {read : Pair → Value}

private def hashCode : List Instr :=
  [.step (.scalar 2 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.bin .mul 1 (.reg 2) (.lit 11400714819323198485)) 2 2, .ret true]
private def equalCode : List Instr := [.step (.set 2 (.lit 1)) 1 1, .ret true]

private def code (hash locate equal : String) : List Instr :=
  [.step (.call hash [] [2,3] []) 1 1,
   .step (.call locate [] [1,3,6] []) 2 2,
   .step (.set 4 (.reg 6)) 3 3,
   .step (.borrowCell 5 0 (.reg 6)) 4 16,
   .step (.scalar 7 (.project 5 ⟨true,[0]⟩)) 5 5,
   .step (.cmp .eq (.reg 7) (.reg 3)) 6 12,
   .step (.borrow 8 5 ⟨true,[1]⟩) 7 7,
   .step (.clear 9) 8 8,
   .step (.call equal [] [8,2,9] []) 17 17,
   .step (.cmp .eq (.reg 9) (.lit 0)) 11 10,
   .ret true,
   .step (.drop 9) 12 12,
   .step (.drop 5) 13 13,
   .step (.bin .add 10 (.reg 4) (.lit 1)) 14 14,
   .step (.bin .band 4 (.reg 10) (.reg 1)) 15 15,
   .step (.borrowCell 5 0 (.reg 4)) 4 16,
   .ret false,
   .step (.endLoans [8]) 9 9]

structure Certificate (p : Checked) (q : CheckedProc) where
  hash : Worker p (fun w => PLift (Body w hashCode 1))
  locate : Worker p Home.Certificate
  equal : Worker p (fun w => PLift (Body w equalCode 0))
  body : Body q (code hash.name locate.name equal.name) 5

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let hash ← Worker.find? p q 0 (fun w => body? w hashCode 1)
  let locate ← Worker.find? p q 1 Home.certify?
  let equal ← Worker.find? p q 8 (fun w => body? w equalCode 0)
  return ⟨hash,locate,equal,(← body? q (code hash.name locate.name equal.name) 5).down⟩

private def query (k : UInt64) := some (Value.reference (.word k))
private def bucket (read : Pair → Value) (p : Pair) := Value.reference (p.record read)
def args (read : Pair → Value) (t : Table) (k : UInt64) : Slots :=
  #[some (.reference (t.storage read)),word (mask t.width),query k,none,none,none]

def result (read : Pair → Value) (t : Table) (k : UInt64) : Slots :=
  #[some (.reference (t.storage read)),word (mask t.width),query k,word (digest k),word (t.cursor k).toUInt64,
    (t.get k).map fun v => bucket read ⟨k,v⟩]

private theorem hashed (c : Certificate p q) :
    Returns p policy 3 (frame c.hash.proc #[query k,none]) m true #[query k,word (digest k)] m := by
  let mid := #[query k,none,word k]
  let out := #[query k,word (digest k),word k]
  have mult : runOp policy mid m (.bin .mul 1 (.reg 2) (.lit 11400714819323198485)) = .ok ⟨true,out,m⟩ := by
    unfold out; rw [←digest_op]; rfl
  refine ⟨out,?_,rfl⟩
  rw [frame,entry_vacant_locals c.hash.cert.down.vacant]
  calc
    _ = run p policy c.hash.proc m 2 1 mid := step (ok := true) (c.hash.cert.down.site 0) rfl
    _ = run p policy c.hash.proc m 1 2 out := step (c.hash.cert.down.site 1) mult
    _ = _ := ret (c.hash.cert.down.site 2)

private theorem equal (c : Certificate p q) :
    Returns p policy 2 (frame c.equal.proc #[query k,query k,none]) m true #[query k,query k,word 1] m := by
  let out := #[query k,query k,word 1]
  refine ⟨out,?_,rfl⟩
  rw [frame,entry_vacant_locals c.equal.cert.down.vacant]
  calc
    _ = run p policy c.equal.proc m 1 1 out := step (ok := true) (c.equal.cert.down.site 0) rfl
    _ = _ := ret (c.equal.cert.down.site 1)

private def slots (read : Pair → Value) (t : Table) (k : UInt64) (i : Nat) (pair : Option Pair) (hash inc : Option Value)
    (held same : Option Value := none) : Slots :=
  #[some (.reference (t.storage read)),word (mask t.width),query k,word (digest k),word i.toUInt64,pair.map (bucket read),
    word (home t.width k).toUInt64,hash,held,same,inc]

private theorem borrow (fit : i < 2^64) (pair : Option Pair) (atSlot : t.at? i = pair) :
    runOp policy (slots read t k i none h inc) m (.borrowCell 5 0 (.reg 4)) =
      .ok ⟨pair.isSome,slots read t k i pair h inc,m⟩ := by
  let s := slots read t k i none h inc
  have pos : readArg s (.reg 4) = .ok i.toUInt64 := rfl
  have table : liveAt s 0 = .ok (.reference (.indexed t.len (t.buckets read))) := rfl
  change runOp _ s _ _ = _
  simp only [runOp,pos,table,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fit,
    Table.buckets_at,atSlot]
  cases pair <;> rfl

private theorem inspect (c : Certificate graph q) (atSlot : t.at? i = some x) (fit : i < 2^64) :
    run graph policy q m (fuel+3) 15 (slots read t k i none h inc) =
      run graph policy q m fuel (if x.key = k then 6 else 12)
        (slots read t k i x (word (digest x.key)) inc) := by
  have eq : IR.Cmp.eq.eval (digest x.key) (digest k) = decide (x.key = k) :=
    Bool.eq_iff_iff.mpr (by simp [IR.Cmp.eval,digest_eq])
  let s := slots read t k i x (word (digest x.key)) inc
  calc
    _ = run graph policy q m (fuel+2) 4 (slots read t k i x h inc) := step (c.body.site 15) (borrow fit _ atSlot)
    _ = run graph policy q m (fuel+1) 5 s := step (ok := true) (c.body.site 4) rfl
    _ = run graph policy q m fuel (if IR.Cmp.eq.eval (digest x.key) (digest k) then 6 else 12) s :=
      step (c.body.site 5) rfl
    _ = _ := by rw [eq]; simp only [decide_eq_true_eq]; rfl

private theorem skip (c : Certificate p q) (layout : Layout t.width) (atSlot : t.at? i = some x)
    (miss : x.key ≠ k) :
    run p policy q m (fuel+6) 15 (slots read t k i none h inc) =
      run p policy q m fuel 15 (slots read t k (next t.width i) none (word (digest x.key)) (word (i.toUInt64+1))) := by
  let h' := word (digest x.key)
  let inc' := word (i.toUInt64+1)
  let s := slots read t k i x h' inc
  let a := slots read t k i none h' inc
  let b := slots read t k i none h' inc'
  let d := slots read t k (next t.width i) none h' inc'
  have lt := Table.inside atSlot
  have drop : runOp policy s m (.drop 5) = .ok ⟨true,a,m⟩ := by
    change Except.ok (Effect.mk true a (release (.reference (x.record read)) m)) = _
    rw [release]
  have maskOp : runOp policy b m (.bin .band 4 (.reg 10) (.reg 1)) = .ok ⟨true,d,m⟩ := by
    change Except.ok (Effect.mk true (b.set! 4 (word ((i.toUInt64+1) &&& mask t.width))) m) = _
    rw [next_op layout lt]; rfl
  calc
    _ = run p policy q m (fuel+3) 12 s := by rw [inspect c atSlot (Nat.lt_trans lt layout.fits),if_neg miss]
    _ = run p policy q m (fuel+2) 13 a := step (c.body.site 12) drop
    _ = run p policy q m (fuel+1) 14 b := step (ok := true) (c.body.site 13) rfl
    _ = _ := step (c.body.site 14) maskOp

-- Reduce the returned frame as list updates to avoid repeated array bounds reductions.
local macro "restoreProbe" : tactic => `(tactic|
  (apply Array.toList_inj.mp
   simp only [moveArgs,restoreArgs,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
     Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds]
   rfl))

private theorem accept (c : Certificate p q) (val : t.get k = some value) :
    Returns p policy 8 ⟨q,6,slots read t k (t.cursor k) (some ⟨k,value⟩) (word (digest k)) inc⟩ m true (result read t k) m := by
  let seen := fun key tag => slots read t k (t.cursor k) (some ⟨k,value⟩) (word (digest k)) inc key tag
  let a := seen (query k) none
  let b := seen (query k) (word 1)
  let out := seen none (word 1)
  have rest : Returns p policy 3 ⟨q,17,b⟩ m true (result read t k) m := by
    refine ⟨out,?_,by rw [result,val]; rfl⟩
    calc
      _ = run p policy q m 2 9 out := step (ok := true) (c.body.site 17) rfl
      _ = run p policy q m 1 10 out := step (ok := false) (c.body.site 9) rfl
      _ = _ := ret (c.body.site 10)
  have resumed : Returns p policy 6 ⟨q,8,a⟩ m true (result read t k) m :=
    c.equal.call (s := a) (c.body.site 8) rfl (equal (k := k) c) (Nat.le_refl _) (by restoreProbe) rest
  apply resumed.before
  calc
    _ = run p policy q m 7 7 a := step (ok := true) (c.body.site 6) rfl
    _ = _ := step (ok := true) (c.body.site 7) rfl

private theorem endProbe (c : Certificate p q) (v : t.Valid) :
    Returns p policy 11 ⟨q,15,slots read t k (t.cursor k) none h inc⟩ m (t.get k).isSome (result read t k) m := by
  have slot := v.terminal k
  have fit := v.cursor_fit k
  cases val : t.get k with
  | none =>
    rw [val] at slot
    let s := slots read t k (t.cursor k) none h inc
    refine ⟨s,?_,by rw [result,val]; rfl⟩
    calc
      _ = run p policy q m 10 16 s := step (c.body.site 15) (borrow fit none slot)
      _ = _ := ret (c.body.site 16)
  | some value =>
    rw [val] at slot
    let x : Pair := ⟨k,value⟩
    have e := inspect (read:=read) (policy := policy) (m := m) (h := h) (inc := inc) (k := k)
      (x := x) (fuel := 8) c slot fit
    rw [if_pos (show x.key = k from rfl)] at e
    exact (accept c val).before e

private def pending (read : Pair → Value) (t : Table) (k : UInt64) (i : Nat) (tmp : Option Value × Option Value) :=
  slots read t k i none tmp.1 tmp.2

private theorem loop (c : Certificate p q) (v : t.Valid) :
    Returns p policy (11+6*t.depth k) ⟨q,15,slots read t k (home t.width k) none none none⟩ m
      (t.get k).isSome (result read t k) m := by
  obtain ⟨tmp,walk⟩ := v.approach (m := m) (policy := policy) (k := k) (tmp := (none,none)) (fuel := 11)
    6 (pending read t k) (fun _ i _ x hit ne =>
      ⟨(word (digest x.key),word (i.toUInt64+1)),skip c v.layout hit ne⟩)
  exact (endProbe c v (h := tmp.1) (inc := tmp.2)).before walk

/-- The initial read uses the computed home, which the prologue also saved as the cursor. -/
private theorem first (c : Certificate p q) (v : t.Valid) :
    let s := slots read t k (home t.width k) none none none
    run p policy q m (fuel+1) 3 s = run p policy q m (fuel+1) 15 s := by
  let i := home t.width k
  have fits : i < 2^64 := by
    by_cases zero : t.width = 0
    · simp [i,zero]
    exact Nat.lt_trans (home_lt k (by omega)) v.layout.fits
  have get := borrow (read:=read) (policy := policy) (m := m) (k := k) (t := t) (h := none) (inc := none)
    fits (t.at? i) rfl
  exact (step (c.body.site 3) get).trans (step (c.body.site 15) get).symm

theorem Certificate.probe (c : Certificate p q) (v : t.Valid) :
    Returns p policy (20+6*t.depth k) (frame q (args read t k)) m (t.get k).isSome (result read t k) m := by
  let initial : Option Value → Slots := fun pos =>
    #[some (.reference (t.storage read)),word (mask t.width),query k,word (digest k),none,none,pos,none,none,none,none]
  let a := initial none
  let b := initial (word (home t.width k).toUInt64)
  let s := slots read t k (home t.width k) none none none
  let n := 11+6*t.depth k
  have e : run p policy q m n 3 s = run p policy q m n 15 s := by
    rw [show n = (10+6*t.depth k)+1 by unfold n;omega]
    exact first c v
  have done : Returns p policy (n+1) ⟨q,2,b⟩ m (t.get k).isSome (result read t k) m :=
    ((loop c v).before e).before (step (ok := true) (c.body.site 2) rfl)
  have loc := Home.Certificate.locates (p := p) (policy := policy) (m := m) c.locate.cert v.layout.fits k
  have located : Returns p policy (4+(n+1)) ⟨q,1,a⟩ m (t.get k).isSome (result read t k) m :=
    c.locate.call (s := a) (c.body.site 1) rfl loc (Nat.le_refl _) (by restoreProbe) done
  rw [frame,entry_vacant_locals c.body.vacant,show 20+6*t.depth k = 4+(4+(n+1)) by unfold n;omega]
  exact c.hash.call (c.body.site 0) rfl (hashed (k := k) c) (Nat.le_refl _) (by restoreProbe) located

end Vive.Core.Reference.Library.WordMap.Candidate
