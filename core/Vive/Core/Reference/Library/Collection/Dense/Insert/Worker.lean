-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Model

/-! Each exchange keeps the intended list unchanged after the carried
    value is inserted at the next position. A final put consumes it. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open Machine
variable {cap : Nat} {xs : Array Value} {i : UInt64} {x : Value}

private def code : List Instr :=
  [.step (.len 3 0) 1 1,.step (.capacity 4 0) 2 2,
   .step (.cmp .le (.reg 1) (.reg 3)) 3 11,.step (.cmp .lt (.reg 3) (.reg 4)) 4 11,
   .step (.set 5 (.reg 1)) 5 5,.step (.cmp .lt (.reg 5) (.reg 3)) 6 9,
   .step (.exchange 0 (.reg 5) 2) 7 11,.step (.bin .add 5 (.reg 5) (.lit 1)) 8 8,
   .jump 5,.step (.put 0 2) 10 11,.ret true,.ret false]
abbrev Certificate (q : CheckedProc) := Body q code 3
def read? [DecidableEq Instr] (q : CheckedProc) := body? q code 3

def state (cap : Nat) (xs : Array Value) (i : UInt64) (x : Value) (pos : Option Value := none) :=
  #[some (.buffer cap xs),word i,some x,word xs.size.toUInt64,word cap.toUInt64,pos]

def carrying (cap : Nat) (xs : Array Value) (i : UInt64) (x : Value) (j : Nat) :=
  state cap xs i x (word j.toUInt64)

private theorem advance (h : Certificate q) (fit : xs.size < 2^64) (hit : j < xs.size) :
    run p policy q m (fuel+4) 5 (carrying cap xs i x j) =
      run p policy q m fuel 5 (carrying cap (xs.set j x) i xs[j] (j+1)) := by
  let before := carrying cap xs i x j
  let swap := carrying cap (xs.set j x) i xs[j] j
  have low := Nat.lt_trans hit fit
  have lt : IR.Cmp.lt.eval j.toUInt64 xs.size.toUInt64 = true := by
    simp [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' low,UInt64.toNat_ofNat_of_lt' fit,hit]
  have guard_ : runOp policy before m (.cmp .lt (.reg 5) (.reg 3)) = .ok ⟨true,before,m⟩ := by rw [←lt];rfl
  have exchange : runOp policy before m (.exchange 0 (.reg 5) 2) = .ok ⟨true,swap,m⟩ := by
    rw [exchange_buffer_at (cap:=cap) (cells:=xs) (i:=j.toUInt64) (item:=x) rfl rfl rfl,
      UInt64.toNat_ofNat_of_lt' low,IndexedBuffer.exchange,dif_pos hit]
    simp only [swap,carrying,state,Array.size_set];rfl
  have next : runOp policy swap m (.bin .add 5 (.reg 5) (.lit 1)) =
      .ok ⟨true,carrying cap (xs.set j x) i xs[j] (j+1),m⟩ := by
    rw [carrying,show (j+1).toUInt64=j.toUInt64+1 by simp];rfl
  exact (step (h.site 5) guard_).trans ((step (h.site 6) exchange).trans ((step (h.site 7) next).trans (jump (h.site 8))))

private theorem finish (h : Certificate q) (spare : xs.size < cap) :
    Returns p policy 3 ⟨q,5,carrying cap xs i x xs.size⟩ m true (slots cap (insertAt xs xs.size x) i none) m := by
  rw [last]
  let s := carrying cap xs i x xs.size
  have no : IR.Cmp.lt.eval xs.size.toUInt64 xs.size.toUInt64 = false := by simp [IR.Cmp.eval]
  have guard_ : runOp policy s m (.cmp .lt (.reg 5) (.reg 3)) = .ok ⟨false,s,m⟩ := by rw [←no];rfl
  have push := put_at (policy:=policy) (mem:=m) (show liveAt s 0 = .ok (.buffer cap xs) from rfl)
    (show liveAt s 2 = .ok x from rfl)
  rw [if_pos spare] at push
  exact ⟨_,(step (h.site 5) guard_).trans ((step (h.site 9) push).trans (ret (h.site 10))),rfl⟩

theorem Certificate.loop (h : Certificate q) (fit : xs.size < 2^64) (spare : xs.size < cap) (distance : j+n=xs.size) :
    Returns p policy (4*n+3) ⟨q,5,carrying cap xs i x j⟩ m true (slots cap (insertAt xs j x) i none) m := by
  induction n generalizing xs x j with
  | zero =>
    simp only [Nat.add_zero] at distance
    rw [distance];exact finish h spare
  | succ n ih =>
    have hit : j < xs.size := by omega
    have rest := ih (xs:=xs.set j x) (x:=xs[j]) (j:=j+1) (by simpa) (by simpa) (by simp;omega)
    rw [carried hit x] at rest
    exact rest.before (advance h fit hit)
end Vive.Core.Reference.Library.Collection.Dense.Insert
