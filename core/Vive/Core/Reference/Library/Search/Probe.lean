-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Search.Kernel
import Vive.Core.ReferenceFacts
import Vive.Core.ReferenceHistory

/-! Track the search interval through ordinary scalar and span operations.
    A failed word load has an index at least the encoded extent. -/
namespace Vive.Core.Reference.Library.Search

namespace Probe
open IR

def read (s : Slots) (arg : Arg) := (readArg s arg).toOption.getD 0
def extent (s : Slots) (i : Nat) := ((readLength s i).toOption.getD 0).toUInt64
def write (s : Slots) (i : Nat) (w : UInt64) := s.set! i (some (.word w))

private theorem read_ok (h : readArg s arg = .ok x) : read s arg = x := by simp [read,h,Except.toOption]
private theorem size_ok (h : readLength s i = .ok n) : extent s i = n.toUInt64 := by simp [extent,h,Except.toOption]
@[simp] theorem lit (s : Slots) (w : UInt64) : read s (.lit w) = w := rfl

@[simp] theorem fresh (s : Slots) (h : i < s.size) : read (write s i w) (.reg i) = w := by
  apply read_ok
  simp [write,readArg,liveAt,Array.set!_eq_setIfInBounds,h,bind,Except.bind,pure,Except.pure]

@[simp] theorem other (s : Slots) (h : i ≠ j) : read (write s i w) (.reg j) = read s (.reg j) := by
  simp [read,write,readArg,liveAt,Array.set!_eq_setIfInBounds,h]

@[simp] theorem same (s : Slots) (h : i ≠ j) : extent (write s i w) j = extent s j := by
  simp only [extent,write,readLength_congr (liveAt_set_other h)]

def effect (s t : Slots) (dst y n : Nat) : Op → Prop
  | .set k a => dst = y ∧ t = write s k (read s a)
  | .len k i => dst = y ∧ t = write s k (extent s i)
  | .bin f k a b => dst = y ∧ t = write s k (f.eval (read s a) (read s b))
  | .cmp f a b => dst = (if f.eval (read s a) (read s b) then y else n) ∧ t = s
  | .select f k a b x z => dst = y ∧ t = write s k (if f.eval (read s a) (read s b) then read s x else read s z)
  | .load k i a => (dst = y ∧ ∃ v, t = write s k v) ∨ (dst = n ∧ (extent s i).toNat ≤ (read s a).toNat)
  | _ => True

def transition (l : Scratch) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  match (Kernel.code l)[pc]? with
  | some (.step op y n) => effect s t dst y n op
  | some (.jump j) => dst = j ∧ t = s
  | _ => False

private theorem result (run : runOp p s m op = .ok out) :
    effect s out.slots (if out.ok then y else n) y n op := by
  cases op <;> try exact True.intro
  case set k a =>
    cases h : readArg s a <;> simp [runOp,h,bind,Except.bind,pure,Except.pure] at run
    cases run; simp [effect,write,read_ok h]
  case len k i =>
    cases h : readLength s i <;> simp [runOp,h,bind,Except.bind,pure,Except.pure] at run
    cases run; simp [effect,write,size_ok h]
  case bin f k a b | cmp f a b =>
    cases h : readArg s a <;> cases j : readArg s b <;> simp [runOp,h,j,bind,Except.bind,pure,Except.pure] at run
    cases run; simp [effect,write,read_ok h,read_ok j]
  case select f k a b x z =>
    cases h : readArg s a <;> cases j : readArg s b <;> simp [runOp,h,j,bind,Except.bind,pure,Except.pure] at run
    rename_i u v
    cases flag : f.eval u v <;> simp [flag] at run
    · cases l : readArg s z <;> simp [l] at run
      cases run; simp [effect,write,flag,read_ok h,read_ok j,read_ok l]
    · cases l : readArg s x <;> simp [l] at run
      cases run; simp [effect,write,flag,read_ok h,read_ok j,read_ok l]
  case load k i a =>
    cases h : readWords s i <;> cases j : readArg s a <;> simp [runOp,h,j,bind,Except.bind,pure,Except.pure] at run
    rename_i xs w
    cases l : xs[w.toNat]? <;> simp [l] at run
    · cases run; right; refine ⟨rfl,?_⟩
      rw [read_ok j,size_ok (readLength_of_readWords h)]
      have bound : xs.size ≤ w.toNat := by
        by_cases yes : w.toNat < xs.size
        · simp [yes] at l
        · omega
      exact Nat.le_trans (Nat.mod_le _ _) bound
    · cases run; exact .inl ⟨rfl,_,rfl⟩

theorem move (k : Kernel proc l) (step : RawStep proc p pc s dst t) : transition l pc s dst t := by
  cases step with
  | op hit ran => simp only [transition,←k.site,hit]; exact result ran
  | jump hit => simp [transition,←k.site,hit]
  | denied hit event => simp only [transition,←k.site,hit]; cases event <;> exact True.intro
  | scheduled hit event => simp only [transition,←k.site,hit]; cases event <;> exact True.intro
  | windowRefused hit | call hit => simp [transition,←k.site,hit,effect]

end Probe

end Vive.Core.Reference.Library.Search
