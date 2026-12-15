-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Sparse.Row
import Vive.Core.IR.Comparison.Proof

/-! The sparse-clear worker takes every live value exactly
    once in increasing physical order. Nested owners contribute
    their full release histories to the resulting memory. -/
namespace Vive.Core.Reference.Library.Sparse

namespace Sweep
open Machine
private structure Guard where
  test : IR.Cmp
  k : UInt64
  reversed : Bool
  empty : Bool
  accepted : test.zeroEdge? k reversed = some empty

private def Guard.op (g : Guard) : Op :=
  if g.reversed then .cmp g.test (.lit g.k) (.reg 3) else .cmp g.test (.reg 3) (.lit g.k)

private def code (g : Guard) : List Instr :=
  [.step (.slen 3 0) 1 1,.step (.scap 4 0) 2 2,.step (.set 5 (.lit 0)) 3 3,
   .step g.op (if g.empty then 10 else 4) (if g.empty then 4 else 10),
   .step (.sfind 1 0 (.reg 5) (.reg 4)) 5 5,.step (.stake 0 (.reg 1) 2) 6 10,
   .step (.drop 2) 7 7,.step (.bin .sub 3 (.reg 3) (.lit 1)) 8 8,
   .step (.bin .add 5 (.reg 1) (.lit 1)) 9 9,.jump 3,.ret true]

def Certificate (q : CheckedProc) := ∃ g, Body q (code g) 5

def certify? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Certificate q)) := do
  let .step (.cmp test a b) .. ← q.code[3]? | none
  let (k,reversed) ← match a,b with | .lit n,_ => some (n,true) | _,.lit n => some (n,false) | _,_ => none
  let ⟨edge,accepted⟩ ← (test.zeroEdge? k reversed).attach
  let g := Guard.mk test k reversed edge accepted
  let c ← body? q (code g) 5
  return ⟨g,c.down⟩

private theorem next (c : Body q (code g) 5) (read : readArg s (.reg 3) = .ok v) :
    run p policy q m (n+1) 3 s = run p policy q m n (if v == 0 then 10 else 4) s := by
  have test : runOp policy s m g.op = .ok ⟨if v == 0 then g.empty else !g.empty,s,m⟩ := by
    rw [←IR.Cmp.zeroEdge_eval g.accepted v]
    have lit : readArg s (.lit g.k) = .ok g.k := rfl
    cases h : g.reversed <;> simp [Guard.op,h,runOp,read,lit,bind,Except.bind,pure,Except.pure]
  have one := step (p:=p) (n:=n) (c.site 3) test
  cases z : g.empty <;> cases b : (v == 0) <;> simpa [z,b] using one

private def slots (i : Nat) (xs : Row) (j : Option Value) :=
  #[some (entry i xs),j,none,word (count xs).toUInt64,word (i+xs.length).toUInt64,word i.toUInt64]

private theorem start (c : Body q (code g) 5) (xs : Row) :
    exec p policy (fuel+3) (frame q (slot (entry 0 xs))) [] m = run p policy q m fuel 3 (slots 0 xs none) := by
  let a := #[some (entry 0 xs),none,none,word (count xs).toUInt64,none,none]
  let b := a.set! 4 (word (0+xs.length).toUInt64)
  have read : readIndexed a 0 = .ok (count xs,cells 0 xs) := rfl
  have cap : runOp policy a m (.scap 4 0) = .ok ⟨true,b,m⟩ := by
    simp only [runOp,read,size,bind,Except.bind,pure,Except.pure]; rfl
  rw [frame,entry_vacant_locals c.vacant]
  calc
    _ = run p policy q m (fuel+2) 1 a := step (ok := true) (c.site 0) rfl
    _ = run p policy q m (fuel+1) 2 b := step (c.site 1) cap
    _ = _ := step (ok := true) (c.site 2) rfl

private theorem scan (h : xs=pad k (some v::ys)) (fit : i+xs.length < 2^64) :
    runOp policy (slots i xs old) m (.sfind 1 0 (.reg 5) (.reg 4)) =
      .ok ⟨true,slots i xs (word (i+k).toUInt64),m⟩ := by
  let s := slots i xs old
  have read : readIndexed s 0 = .ok (count xs,cells i xs) := rfl
  have a : readArg s (.reg 5) = .ok i.toUInt64 := rfl
  have b : readArg s (.reg 4) = .ok (i+xs.length).toUInt64 := rfl
  have pos : IndexedBuffer.findOccupied (cells i xs) i (i+xs.length)=i+k := h.symm ▸ first i k v ys
  change runOp _ s _ _ = _
  simp only [runOp,read,a,b,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_ofNat_of_lt' (show i<2^64 by omega),
    bind,Except.bind,pure,Except.pure,pos]; rfl

private theorem fewer (h : xs=pad k (some v::ys)) : count xs=count ys+1 := by
  simp only [count,h,padded,occupied,List.length_cons]
private theorem span_ (h : xs=pad k (some v::ys)) : (i+k+1)+ys.length=i+xs.length := by
  rw [h,length,List.length_cons]; omega

private theorem consume (c : Body q (code g) 5) (h : xs=pad k (some v::ys)) (fit : i+xs.length<2^64) :
    run p policy q m (fuel+7) 3 (slots i xs old) =
      run p policy q (release v m) fuel 3 (slots (i+k+1) ys (word (i+k).toUInt64)) := by
  let j := i+k
  let pos := word j.toUInt64
  let s := slots i xs old
  let current := slots i xs pos
  let dropped := current.set! 0 (some (entry (j+1) ys))
  let taken := dropped.set! 2 (some v)
  let counted := dropped.set! 3 (word (count ys).toUInt64)
  let final := slots (j+1) ys pos
  have n := fewer h
  have len : (j+1)+ys.length=i+xs.length := span_ h
  have small : count xs<2^64 := by have := width xs; omega
  have nz : ((count xs).toUInt64 == 0) = false := by
    simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' small]; omega
  have read : readArg s (.reg 3) = .ok (count xs).toUInt64 := rfl
  have take : runOp policy current m (.stake 0 (.reg 1) 2) = .ok ⟨true,taken,m⟩ := by
    have read : readIndexed current 0 = .ok (count xs,cells i xs) := rfl
    have a : readArg current (.reg 1) = .ok j.toUInt64 := rfl
    have b : (cells i xs)[j]? = some (some v) := h.symm ▸ inspect i k v ys
    have d : (cells i xs).set! j none = cells (j+1) ys := h.symm ▸ clear i k v ys
    simp only [runOp,read,a,b,d,n,Nat.add_sub_cancel,UInt64.toNat_ofNat_of_lt' (show j<2^64 by omega),
      bind,Except.bind,pure,Except.pure]; rfl
  have dispose : runOp policy taken m (.drop 2) = .ok ⟨true,dropped,release v m⟩ := rfl
  have decrease : runOp policy dropped (release v m) (.bin .sub 3 (.reg 3) (.lit 1)) = .ok ⟨true,counted,release v m⟩ := by
    have word_ : (count xs).toUInt64-1=(count ys).toUInt64 := by rw [n]; simp
    unfold counted; rw [←word_]; rfl
  have inc : runOp policy counted (release v m) (.bin .add 5 (.reg 1) (.lit 1)) = .ok ⟨true,final,release v m⟩ := by
    unfold final slots; rw [len,show (j+1).toUInt64=j.toUInt64+1 by simp]; rfl
  calc
    _ = run p policy q m (fuel+6) 4 s := by simpa [nz] using next (n:=fuel+6) c read
    _ = run p policy q m (fuel+5) 5 current := step (c.site 4) (scan h fit)
    _ = run p policy q m (fuel+4) 6 taken := step (c.site 5) take
    _ = run p policy q (release v m) (fuel+3) 7 dropped := step (c.site 6) dispose
    _ = run p policy q (release v m) (fuel+2) 8 counted := step (c.site 7) decrease
    _ = run p policy q (release v m) (fuel+1) 9 final := step (c.site 8) inc
    _ = _ := jump (c.site 9)

private theorem loop (c : Body q (code g) 5) (fit : i+xs.length<2^64) (remaining : count xs=n) :
    Returns p policy (7*n+2) ⟨q,3,slots i xs old⟩ m true (slot (blank (i+xs.length))) (dispose xs m) := by
  induction n generalizing xs old i m with
  | zero =>
    let s := slots i xs old
    have e : items xs=[] := List.length_eq_zero_iff.mp remaining
    have read : readArg s (.reg 3) = .ok 0 := by
      change Except.ok (count xs).toUInt64 = _
      rw [remaining];rfl
    rw [dispose,e,←done remaining i]
    exact ⟨s,(next c read).trans (ret (c.site 10)),rfl⟩
  | succ n ih =>
    obtain ⟨k,v,ys,e⟩ := found (show 0<count xs by omega)
    have len : i+k+1+ys.length=i+xs.length := span_ e
    have add := fewer e
    have fin : dispose xs m=dispose ys (release v m) := by simp only [dispose,e,padded,occupied,List.foldl_cons]
    have rest := ih (m:=release v m) (old:=word (i+k).toUInt64) (xs:=ys) (i:=i+k+1) (by omega) (by omega)
    rw [len,←fin] at rest
    exact rest.before (consume c e fit)

theorem Certificate.sweeps (c : Certificate q) (fit : xs.length<2^64) :
    Returns p policy (cost xs) (frame q (slot (entry 0 xs))) m true (slot (blank xs.length)) (dispose xs m) := by
  obtain ⟨g,c⟩ := c
  have rest := loop (i:=0) (xs:=xs) (m:=m) (policy:=policy) (p:=p) (old:=none) c (by omega) rfl
  rw [Nat.zero_add] at rest
  exact rest.before (start c xs)
end Sweep

end Vive.Core.Reference.Library.Sparse
