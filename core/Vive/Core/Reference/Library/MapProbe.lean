-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Model
import Vive.Core.Reference.Library.WordMap.Placement
import Vive.Core.Reference.Library.Call

/-! The shared borrowed probe. A cached digest can reject a bucket.
    A digest match calls the selected equality worker. -/
namespace Vive.Core.Reference.Library.MapProbe
open Machine
open WordMap (Layout mask next next_op)
open MapScan (Pair)
variable {H L E : CheckedProc → Type}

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

structure Certificate (H L E : CheckedProc → Type) (p : Checked) (q : CheckedProc) where
  hash : Worker p H
  locate : Worker p L
  equal : Worker p E
  body : Body q (code hash.name locate.name equal.name) 5

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc)
    (hash? : ∀ w, Option (H w)) (locate? : ∀ w, Option (L w)) (equal? : ∀ w, Option (E w)) :
    Option (Certificate H L E p q) := do
  let hash ← Worker.find? p q 0 hash?
  let locate ← Worker.find? p q 1 locate?
  let equal ← Worker.find? p q 8 equal?
  return ⟨hash,locate,equal,(← body? q (code hash.name locate.name equal.name) 5).down⟩

structure Query where
  len : Nat
  cells : Array (Option Value)
  width : Nat
  key : Value
  hash : UInt64
  start : Nat

namespace Query
def row (x : Query) := some (Value.reference (.indexed x.len x.cells))
def ref (x : Query) := some (Value.reference x.key)
def args (x : Query) : Slots := #[x.row,word (mask x.width),x.ref,none,none,none]
def result (x : Query) (i : Nat) (hit : Option Pair) : Slots :=
  #[x.row,word (mask x.width),x.ref,word x.hash,word i.toUInt64,hit.map fun y => .reference y.bucket]

private def slots (x : Query) (i : Nat) (hit : Option Pair) (h inc : Option Value)
    (held same : Option Value := none) : Slots :=
  #[x.row,word (mask x.width),x.ref,word x.hash,word i.toUInt64,hit.map fun y => .reference y.bucket,
    word x.start.toUInt64,h,held,same,inc]

def reaches (x : Query) (p : Checked) (policy : RunPolicy) (q : CheckedProc) (m : Memory)
    (fuel i j : Nat) (hit : Option Pair) :=
  ∀ h inc, Returns p policy fuel ⟨q,15,x.slots i none h inc⟩ m hit.isSome (x.result j hit) m

def comparison (x : Query) (y : Pair) (tag : Option Value) : Slots :=
  #[some (.reference y.key),x.ref,tag]
theorem reaches.extend {x : Query} (r : x.reaches p policy q m n i j hit) (h : n≤l) :
    x.reaches p policy q m l i j hit :=
  fun a b => (r a b).extend h

/-- Sum the cost of the actual path. Only equal digests require key comparison. -/
theorem walk {x : Query} (pos spent : Nat → Nat)
    (pass_ : ∀ i, i<d → ∀ n, x.reaches p policy q m n (pos (i+1)) j hit →
      ∃ fee, spent (i+1) = spent i + fee ∧ x.reaches p policy q m (n+fee) (pos i) j hit)
    (stop : x.reaches p policy q m n (pos d) j hit) :
    x.reaches p policy q m (n+spent d) (pos 0) j hit := by
  have from_ (i) (le : i≤d) (f) (rest : x.reaches p policy q m f (pos i) j hit) :
      x.reaches p policy q m (f+spent i) (pos 0) j hit := by
    induction i generalizing f with
    | zero => exact rest.extend (by omega)
    | succ i ih =>
      obtain ⟨fee,sum,first⟩ := pass_ i (by omega) f rest
      exact (ih (by omega) _ first).extend (by omega)
  exact from_ d (Nat.le_refl _) n stop
end Query

namespace Certificate
variable {x : Query} {y : Pair} (c : Certificate H L E p q)

private theorem borrow (fit : i < 2^64) (pair : Option Pair) (atSlot : x.cells[i]?.join = pair.map Pair.bucket) :
    runOp policy (x.slots i none h inc) m (.borrowCell 5 0 (.reg 4)) =
      .ok ⟨pair.isSome,x.slots i pair h inc,m⟩ := by
  let s := x.slots i none h inc
  have pos : readArg s (.reg 4) = .ok i.toUInt64 := rfl
  have table : liveAt s 0 = .ok (.reference (.indexed x.len x.cells)) := rfl
  change runOp _ s _ _ = _
  simp only [runOp,pos,table,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fit,atSlot]
  cases pair <;> rfl

include c
private theorem inspect (atSlot : x.cells[i]?.join = some y.bucket) (fit : i < 2^64) :
    run p policy q m (fuel+3) 15 (x.slots i none h inc) =
      run p policy q m fuel (if y.hash = x.hash then 6 else 12) (x.slots i y (word y.hash) inc) := by
  let s := x.slots i y (word y.hash) inc
  calc
    _ = run p policy q m (fuel+2) 4 (x.slots i y h inc) := step (c.body.site 15) (borrow fit (some y) atSlot)
    _ = run p policy q m (fuel+1) 5 s := step (ok := true) (c.body.site 4) rfl
    _ = run p policy q m fuel (if IR.Cmp.eq.eval y.hash x.hash then 6 else 12) s := step (c.body.site 5) rfl
    _ = _ := by simp [IR.Cmp.eval,s]

private theorem advance (layout : Layout x.width) (lt : i<x.width) :
    run p policy q m (fuel+3) 12 (x.slots i y h inc) =
      run p policy q m fuel 15 (x.slots (next x.width i) none h (word (i.toUInt64+1))) := by
  let inc' := word (i.toUInt64+1)
  let a := x.slots i none h inc
  let b := x.slots i none h inc'
  let d := x.slots (next x.width i) none h inc'
  have drop : runOp policy (x.slots i y h inc) m (.drop 5) = .ok ⟨true,a,m⟩ := by
    change Except.ok (Effect.mk true a (release (.reference y.bucket) m)) = _
    rw [release]
  have maskOp : runOp policy b m (.bin .band 4 (.reg 10) (.reg 1)) = .ok ⟨true,d,m⟩ := by
    change Except.ok (Effect.mk true (b.set! 4 (word ((i.toUInt64+1) &&& mask x.width))) m) = _
    rw [next_op layout lt]; rfl
  calc
    _ = run p policy q m (fuel+2) 13 a := step (c.body.site 12) drop
    _ = run p policy q m (fuel+1) 14 b := step (ok := true) (c.body.site 13) rfl
    _ = _ := step (c.body.site 14) maskOp

theorem vacant (fit : i<2^64) (hole : x.cells[i]?.join = none) :
    x.reaches p policy q m 2 i i none := by
  intro h inc
  let s := x.slots i none h inc
  refine ⟨s,?_,rfl⟩
  calc
    _ = run p policy q m 1 16 s := step (c.body.site 15) (borrow fit none hole)
    _ = _ := ret (c.body.site 16)

theorem skip (layout : Layout x.width) (lt : i<x.width) (slot : x.cells[i]?.join = some y.bucket)
    (ne : y.hash ≠ x.hash) (rest : x.reaches p policy q m fuel (next x.width i) j hit) :
    x.reaches p policy q m (fuel+6) i j hit := by
  intro h inc
  apply (rest (word y.hash) (word (i.toUInt64+1))).before
  have seen := inspect (policy:=policy) (m:=m) (fuel:=fuel+3) (h:=h) (inc:=inc) c slot (Nat.lt_trans lt layout.fits)
  rw [if_neg ne] at seen
  exact seen.trans (advance c layout lt)

-- Reduce the returned frame as list updates to avoid repeated array bounds reductions.
local macro "restoreProbe" : tactic => `(tactic|
  (apply Array.toList_inj.mp
   simp only [moveArgs,restoreArgs,List.zipIdx_cons,List.zipIdx_nil,List.foldl_cons,List.foldl_nil,
     Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds]
   rfl))

private theorem compare (eq : y.hash = x.hash) (slot : x.cells[i]?.join = some y.bucket) (fit : i<2^64)
    (test : Returns p policy n (frame c.equal.proc (x.comparison y none)) m true (x.comparison y (word answer)) m)
    (rest : Returns p policy fuel ⟨q,9,x.slots i y (word y.hash) inc none (word answer)⟩ m tag out m) :
    Returns p policy (n+fuel+7) ⟨q,15,x.slots i none h inc⟩ m tag out m := by
  let seen := x.slots i y (word y.hash) inc (some (.reference y.key)) none
  let voted := x.slots i y (word y.hash) inc (some (.reference y.key)) (word answer)
  have ended : Returns p policy (fuel+1) ⟨q,17,voted⟩ m tag out m :=
    rest.before (step (ok := true) (c.body.site 17) rfl)
  have tested : Returns p policy (n+1+(fuel+1)) ⟨q,8,seen⟩ m tag out m :=
    c.equal.call (s := seen) (c.body.site 8) rfl test (Nat.le_refl _) (by restoreProbe) ended
  let l := n+1+(fuel+1)
  rw [show n+fuel+7 = (l+2)+3 by unfold l;omega]
  have inspected := inspect (policy:=policy) (m:=m) (fuel:=l+2) (h:=h) (inc:=inc) c slot fit
  rw [if_pos eq] at inspected
  apply tested.before
  calc
    _ = run p policy q m (l+2) 6 (x.slots i y (word y.hash) inc) := inspected
    _ = run p policy q m (l+1) 7 seen := step (ok := true) (c.body.site 6) rfl
    _ = _ := step (ok := true) (c.body.site 7) rfl

theorem hit (fit : i<2^64) (slot : x.cells[i]?.join = some y.bucket) (eq : y.hash = x.hash)
    (test : Returns p policy n (frame c.equal.proc (x.comparison y none)) m true (x.comparison y (word 1)) m) :
    x.reaches p policy q m (n+9) i i (some y) := by
  intro h inc
  apply compare (fuel := 2) c eq slot fit test
  let s := x.slots i y (word y.hash) inc none (word 1)
  refine ⟨s,?_,rfl⟩
  calc
    _ = run p policy q m 1 10 s := step (ok := false) (c.body.site 9) rfl
    _ = _ := ret (c.body.site 10)

theorem collision (layout : Layout x.width) (lt : i<x.width) (slot : x.cells[i]?.join = some y.bucket)
    (eq : y.hash = x.hash)
    (test : Returns p policy n (frame c.equal.proc (x.comparison y none)) m true (x.comparison y (word 0)) m)
    (rest : x.reaches p policy q m fuel (next x.width i) j result) :
    x.reaches p policy q m (fuel+n+12) i j result := by
  intro h inc
  rw [show fuel+n+12 = n+(fuel+5)+7 by omega]
  apply compare c eq slot (Nat.lt_trans lt layout.fits) test
  let s := x.slots i y (word y.hash) inc none (word 0)
  let a := x.slots i y (word y.hash) inc
  have drop : runOp policy s m (.drop 9)=.ok ⟨true,a,m⟩ := by
    change Except.ok (Effect.mk true a (release (.word 0) m)) = _
    rw [release]
  apply (rest (word y.hash) (word (i.toUInt64+1))).before
  calc
    _ = run p policy q m (fuel+4) 11 s := step (ok := true) (c.body.site 9) rfl
    _ = run p policy q m (fuel+3) 12 a := step (c.body.site 11) drop
    _ = _ := advance c layout lt

theorem probe {pair : Option Pair} (fit : x.start<2^64) (atHome : x.cells[x.start]?.join = pair.map Pair.bucket)
    (hash_ : Returns p policy nh (frame c.hash.proc #[x.ref,none]) m true #[x.ref,word x.hash] m)
    (home_ : Returns p policy nl (frame c.locate.proc #[word (mask x.width),word x.hash,none]) m true
      #[word (mask x.width),word x.hash,word x.start.toUInt64] m)
    (walk : x.reaches p policy q m n x.start j result) :
    Returns p policy (nh+nl+3+n) (frame q x.args) m result.isSome (x.result j result) m := by
  let initial : Option Value → Slots := fun pos =>
    #[x.row,word (mask x.width),x.ref,word x.hash,none,none,pos,none,none,none,none]
  let a := initial none
  let b := initial (word x.start.toUInt64)
  let s := x.slots x.start none none none
  have start : run p policy q m n 3 s = run p policy q m n 15 s := by
    cases n with
    | zero => rfl
    | succ n =>
      have get := borrow (policy := policy) (m := m) (h := none) (inc := none) fit pair atHome
      exact (step (c.body.site 3) get).trans (step (c.body.site 15) get).symm
  have done : Returns p policy (n+1) ⟨q,2,b⟩ m result.isSome (x.result j result) m :=
    ((walk none none).before start).before (step (ok := true) (c.body.site 2) rfl)
  have located : Returns p policy (nl+1+(n+1)) ⟨q,1,a⟩ m result.isSome (x.result j result) m :=
    c.locate.call (s := a) (c.body.site 1) rfl home_ (Nat.le_refl _) (by restoreProbe) done
  rw [frame,entry_vacant_locals c.body.vacant,show nh+nl+3+n = nh+1+(nl+1+(n+1)) by omega]
  exact c.hash.call (c.body.site 0) rfl hash_ (Nat.le_refl _) (by restoreProbe) located

end Certificate
end Vive.Core.Reference.Library.MapProbe
