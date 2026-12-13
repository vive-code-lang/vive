-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Kernel
import Vive.Core.Reference.Library.Call

/-! The outer Core procedure lends equal-length child windows to the
    prefix worker; the original lengths settle a tie. -/
namespace Vive.Core.Reference.Library.Bytes.Order.Compare
open Machine
open PrefixWorker (args outputs)

private def windows : List CallWindow := [⟨0,.lit 0,.reg 5,1⟩,⟨1,.lit 0,.reg 5,1⟩]

private def code (prefix_ : String) : List Instr :=
  [.step (.len 3 0) 1 1, .step (.len 4 1) 2 2,
   .step (.select .lt 5 (.reg 3) (.reg 4) (.reg 3) (.reg 4)) 3 3,
   .step (.call prefix_ [] [0,1,6] windows) 4 12,
   .step (.cmp .eq (.reg 6) (.lit 1)) 7 5,
   .step (.set 2 (.reg 6)) 6 6, .ret true,
   .step (.cmp .eq (.reg 3) (.reg 4)) 10 8,
   .step (.select .lt 2 (.reg 3) (.reg 4) (.lit 0) (.lit 2)) 9 9, .ret true,
   .step (.set 2 (.lit 1)) 11 11, .ret true,.ret false]

structure Certificate (k : Checked) (proc : CheckedProc) where
  name : String
  body : Body proc (code name) 4
  target : CheckedProc
  resolved : findProc k name = .ok target
  local_ : target.decl.nativeLeaf.isSome = false
  kernel : PrefixWorker.Certificate target

def certify? [DecidableEq Instr] (k : Checked) (proc : CheckedProc) : Option (Certificate k proc) := do
  let name ← target? proc 3
  let b ← body? proc (code name) 4
  match found : findProc k name with
  | .error _ => none
  | .ok q =>
    if h : q.decl.nativeLeaf.isSome = false then
      let worker ← PrefixWorker.certify? q
      return ⟨name,b.down,q,found,h,worker.down⟩
    none

private def lengths (p : Pair) : Slots :=
  #[view p.left,view p.right,none,word p.left.length.toUInt64,word p.right.length.toUInt64,none,none]

private def beforeCall (p : Pair) := (lengths p).set! 5 (word p.common.toUInt64)
private def afterCall (p : Pair) := (beforeCall p).set! 6 (word p.prefixOrder)
private def parents (p : Pair) := [(1,p.right),(0,p.left)]

private theorem lenLt (p : Pair) (ready : p.Sized) :
    IR.Cmp.lt.eval p.left.length.toUInt64 p.right.length.toUInt64 = decide (p.left.length < p.right.length) :=
  cmp_lt ready.1 ready.2

private theorem lenEq (p : Pair) (ready : p.Sized) :
    IR.Cmp.eq.eval p.left.length.toUInt64 p.right.length.toUInt64 = decide (p.left.length = p.right.length) := by
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' ready.1,UInt64.toNat_ofNat_of_lt' ready.2]

private theorem chooseLen (p : Pair) (ready : p.Sized) :
    runOp policy (lengths p) p.memory (.select .lt 5 (.reg 3) (.reg 4) (.reg 3) (.reg 4)) =
      .ok ⟨true,beforeCall p,p.memory⟩ := by
  have a : readArg (lengths p) (.reg 3) = .ok p.left.length.toUInt64 := rfl
  have b : readArg (lengths p) (.reg 4) = .ok p.right.length.toUInt64 := rfl
  by_cases lt : p.left.length < p.right.length
  · simp [runOp,a,b,lenLt p ready,lt,beforeCall,Pair.common,Nat.min_eq_left (Nat.le_of_lt lt),
      bind,Except.bind,pure,Except.pure]
  · simp [runOp,a,b,lenLt p ready,lt,beforeCall,Pair.common,Nat.min_eq_right (Nat.le_of_not_lt lt),
      bind,Except.bind,pure,Except.pure]

private theorem lengths_exec (c : Certificate k proc) (p : Pair) (ready : p.Sized) :
    exec k policy (n+3) (frame proc (args p)) [] p.memory =
      run k policy proc p.memory n 3 (beforeCall p) := by
  let a : Slots := #[view p.left,view p.right,none,word p.left.length.toUInt64,none,none,none]
  rw [frame,entry_vacant_locals c.body.vacant]
  calc
    _ = run k policy proc p.memory (n+2) 1 a := step (ok := true) (c.body.site 0) rfl
    _ = run k policy proc p.memory (n+1) 2 (lengths p) := step (ok := true) (c.body.site 1) rfl
    _ = _ := step (ok := true) (c.body.site 2) (chooseLen p ready)

private def prepare (p : Pair) (left right : Option ByteView) : Result (Option (Slots × List (Nat × ByteView))) :=
  do
    let some x := left | return none
    let some y := right | return none
    return some (#[view x,view y,none],parents p)

private theorem prepared (p : Pair) (ready : p.Sized) :
    prepareCall (beforeCall p) [0,1,6] windows = .ok (some (args p.cut,parents p)) := by
  have small := Nat.lt_of_le_of_lt (Nat.min_le_left p.left.length p.right.length) ready.1
  have count : p.common.toUInt64.toNat = p.common := UInt64.toNat_ofNat_of_lt' small
  have l : p.left.window 0 p.common = some p.cut.left := by simp [ByteView.window,Pair.cut,Pair.common,Nat.min_le_left]
  have r : p.right.window 0 p.common = some p.cut.right := by simp [ByteView.window,Pair.cut,Pair.common,Nat.min_le_right]
  change prepare p (p.left.window 0 p.common.toUInt64.toNat) (p.right.window 0 p.common.toUInt64.toNat) = _
  rw [count,l,r]
  rfl

private theorem restore3 (caller slots : Slots) (a b : ByteView) (value : Option Value)
    (len : 3 ≤ slots.size) (val : slots[2]? = some value) :
    restoreArgs caller [0,1,6] (restoreParents [(1,b),(0,a)] slots) =
      ((caller.set! 0 (view a)).set! 1 (view b)).set! 6 value := by
  have zero : 0 < slots.size := by omega
  have one : 1 < slots.size := by omega
  let out := restoreParents [(1,b),(0,a)] slots
  have item (i : Nat) : out[i]? = ((slots.set! 1 (view b)).set! 0 (view a))[i]? := rfl
  have lo : out[0]! = view a := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,item,Array.set!_eq_setIfInBounds,zero]
  have hi : out[1]! = view b := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,item,Array.set!_eq_setIfInBounds,one]
  have ans : out[2]! = value := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,item,Array.set!_eq_setIfInBounds,val]
  change ((caller.set! 0 out[0]!).set! 1 out[1]!).set! 6 out[2]! = _
  rw [lo,hi,ans]

private def saved (p : Pair) : Slots :=
  #[none,none,none,word p.left.length.toUInt64,word p.right.length.toUInt64,word p.common.toUInt64,none]

private theorem moved (p : Pair) : moveArgs (beforeCall p) [0,1,6] = saved p := by
  simp [moveArgs,beforeCall,lengths,saved,Array.set!_eq_setIfInBounds]

private theorem restored (p : Pair) (pref : Prefix (outputs p.cut p.prefixOrder) returned) :
    restoreArgs (moveArgs (beforeCall p) [0,1,6]) [0,1,6] (restoreParents (parents p) returned) = afterCall p := by
  have len : 3 ≤ returned.size := pref.size
  have val : returned[2]? = some (word p.prefixOrder) := pref.get 2 (by change 2 < 3; decide)
  rw [parents,restore3 _ _ _ _ _ len val,moved]
  simp [saved,afterCall,beforeCall,lengths,Array.set!_eq_setIfInBounds]

private abbrev Done (k : Checked) (policy : RunPolicy) (proc : CheckedProc) (p : Pair) (fuel pc : Nat) :=
  Returns k policy fuel ⟨proc,pc,afterCall p⟩ p.memory true (outputs p p.order) p.memory

private theorem publish (site : proc.code[pc]? = some (.step op dst dst)) (exit : proc.code[dst]? = some (.ret true))
    (op_ : runOp policy (afterCall p) p.memory op = .ok ⟨true,(afterCall p).set! 2 (word p.order),p.memory⟩) :
    Done k policy proc p 2 pc :=
  ⟨_,(step (ok := true) site op_).trans (ret exit),rfl⟩

private theorem byLength (c : Certificate k proc) (p : Pair) (ready : p.Sized) (same : p.first = p.common) :
    Done k policy proc p 3 7 := by
  have cmp := lenEq p ready
  have ord := lenLt p ready
  by_cases eq : p.left.length = p.right.length
  · have answer : p.order = 1 := by simp [Pair.order,same,eq]
    rw [decide_eq_true eq] at cmp
    have done : Done k policy proc p 2 10 := publish (c.body.site 10) (c.body.site 11) (by rw [answer]; rfl)
    exact done.before (step (ok := true) (c.body.site 7) (by rw [←cmp]; rfl))
  · rw [decide_eq_false eq] at cmp
    have a : readArg (afterCall p) (.reg 3) = .ok p.left.length.toUInt64 := rfl
    have b : readArg (afterCall p) (.reg 4) = .ok p.right.length.toUInt64 := rfl
    have op_ : runOp policy (afterCall p) p.memory (.select .lt 2 (.reg 3) (.reg 4) (.lit 0) (.lit 2)) =
        .ok ⟨true,(afterCall p).set! 2 (word p.order),p.memory⟩ := by
      by_cases less : p.left.length < p.right.length <;>
        simp only [runOp,a,b,ord,less,Pair.order,same,Nat.lt_irrefl,eq,decide_true,decide_false,
          Bool.false_eq_true,↓reduceIte,bind,Except.bind] <;> rfl
    have done : Done k policy proc p 2 8 := publish (c.body.site 8) (c.body.site 9) op_
    exact done.before (step (ok := false) (c.body.site 7) (by rw [←cmp]; rfl))

private theorem result (c : Certificate k proc) (p : Pair) (ready : p.Sized) : Done k policy proc p 4 4 := by
  by_cases same : p.prefixOrder = 1
  · have cmp : IR.Cmp.eq.eval p.prefixOrder 1 = true := by simp [IR.Cmp.eval,same]
    exact (byLength c p ready (p.prefix_eq.mp same)).before (step (ok := true) (c.body.site 4) (by rw [←cmp]; rfl))
  · have cmp : IR.Cmp.eq.eval p.prefixOrder 1 = false := by simp [IR.Cmp.eval,same]
    have diff : p.first < p.common := Nat.lt_of_le_of_ne p.bound (fun h => same (p.prefix_eq.mpr h))
    have ans : p.order = p.prefixOrder := if_pos diff
    have done : Done k policy proc p 2 5 := publish (c.body.site 5) (c.body.site 6) (by rw [ans]; rfl)
    exact (done.extend (fuel := 3) (by decide)).before (step (ok := false) (c.body.site 4) (by rw [←cmp]; rfl))

theorem Certificate.compares (c : Certificate k proc) (p : Pair) (ready : p.Sized) :
    Returns k policy (6*p.common+16) (frame proc (args p)) p.memory true (outputs p p.order) p.memory := by
  have run_ := PrefixWorker.Certificate.compares (k := k) (policy := policy) c.kernel p.cut (PrefixWorker.Ready.cut p ready)
  simp only [PrefixWorker.budget,Pair.cut_order,Pair.cut_common] at run_
  have call : Returns k policy (6*p.common+13) ⟨proc,3,beforeCall p⟩ p.memory true (outputs p p.order) p.memory :=
    invoke (c.body.site 3) (prepared p ready) c.resolved c.local_ run_ (fun _ h => restored p h) (result c p ready)
  exact call.before (lengths_exec c p ready)

end Vive.Core.Reference.Library.Bytes.Order.Compare
