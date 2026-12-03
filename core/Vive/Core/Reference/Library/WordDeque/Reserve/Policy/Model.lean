-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Reallocate.Reader
import Vive.Core.Reference.Library.WordDeque.Reserve.Next
import Vive.Core.Reference.Library.Adapter.Flow.Reader
import Vive.Core.Reference.Library.Adapter.Structure

/-! A geometric reserve advances its trial capacity only while more
    slots are needed. Every trial has the same final capacity as the
    original request and consumes one remaining doubling round. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Reserve
open Adapter

namespace Policy

inductive Branch where | overflow | keep | large | grow
  deriving DecidableEq
def Branch.all : List Branch := [.overflow,.keep,.large,.grow]
def branch (r : Request) :=
  if ¬ need r < 2^64 then Branch.overflow else if need r ≤ r.deq.cap then .keep
  else if need r > top then .large else .grow

theorem representable (r : Request) : (need r < 2^64) ↔ branch r ≠ .overflow := by
  by_cases fit : need r < 2^64 <;> by_cases le : need r ≤ r.deq.cap <;>
    by_cases cap : top < need r <;> simp [branch,fit,le,cap]

theorem increasing (r : Request) (h : branch r ≠ .overflow) : r.deq.cap < need r ↔ branch r ≠ .keep := by
  have fit := (representable r).mpr h
  by_cases le : need r ≤ r.deq.cap <;> by_cases cap : top < need r <;> simp [branch,fit,le,cap] <;> omega

theorem permitted (r : Request) (h : branch r ≠ .overflow) (more : branch r ≠ .keep) :
    need r ≤ top ↔ branch r = .grow := by
  have yes := (representable r).mpr h
  have gt := (increasing r h).mpr more
  simp only [branch,if_neg (show ¬ ¬ need r < 2^64 by omega),if_neg (Nat.not_le.mpr gt)]
  split <;> simp_all <;> omega

theorem same (r : Request) (e : Bool) (h : branch r ≠ .grow) :
    result r e = stay r (decide (branch r = .keep)) := by
  have low : r.deq.cap ≤ top := r.valid.fits
  have ran : top < 2^64 := by decide
  by_cases small : need r ≤ r.deq.cap
  · have fit : need r < 2^64 := by omega
    simp [branch,result,fit,small]
  · have far : ¬ need r ≤ top := by
      intro le
      have fit : need r < 2^64 := by omega
      simp [branch,fit,small,Nat.not_lt.mpr le] at h
    simp only [result,if_neg small,if_neg far]
    have no : branch r ≠ .keep := by
      by_cases overflow : branch r = .overflow
      · simp [overflow]
      · exact (increasing r overflow).mp (by omega)
    simp [no]

structure Growing where
  r : Request
  more : r.deq.cap < need r
  fits : need r ≤ top
def Growing.ofBranch (r : Request) (ok : branch r = .grow) : Growing :=
  ⟨r,(increasing r (by simp [ok])).mpr (by simp [ok]),(permitted r (by simp [ok]) (by simp [ok])).mpr ok⟩
def Growing.forwards (g : Growing) (exact : Bool) : Reallocate.Input :=
  ⟨g.r,width g.r exact,exact,width_valid g.more g.fits⟩
theorem Growing.result (g : Growing) (exact : Bool) : (g.forwards exact).outcome = Reserve.result g.r exact := by
  rw [Reserve.result,if_neg (Nat.not_le.mpr g.more),if_pos g.fits]; rfl

structure Probe where
  g : Growing
  level : Level (need g.r)
  chosen : level.final = width g.r false
def Probe.start (g : Growing) : Probe := ⟨g,Level.begin_ g.r.deq.cap g.r.valid.fits g.fits,rfl⟩
def Probe.next (p : Probe) (h : p.level.more) : Probe := ⟨p.g,p.level.next h,(p.level.final_step h).symm.trans p.chosen⟩
theorem Probe.taken (p : Probe) (h : ¬p.level.more) : width p.g.r false = p.level.width := p.chosen.symm.trans (p.level.final_stop h)

inductive Phase where | begin_ (exact : Bool) (b : Branch) | more (continue_ : Bool) | issue (exact granted : Bool)
  deriving DecidableEq
def Phase.all : List Phase :=
  Branch.all.map (.begin_ false) ++ Branch.all.map (.begin_ true) ++
    [.more false,.more true,.issue false false,.issue true false,.issue false true,.issue true true]
theorem Phase.covers (s : Phase) : s ∈ Phase.all := by
  cases s with
  | begin_ e b => cases e <;> cases b <;> decide
  | more b => cases b <;> decide
  | issue e b => cases e <;> cases b <;> decide

def Phase.exact : Phase → Bool | .begin_ e _ | .issue e _ => e | _ => false
def flag (e : Bool) : UInt64 := if e then 1 else 0
def params (v : Ring) (a : UInt64) (e : Bool) := #[some v.owner,word a,word (flag e)]
def advance (p : Probe) := decide p.level.more
def grant (e : Bool) (g : Growing) := (result g.r e).ok
def Input : Phase → Type
  | .begin_ _ b => Sample branch b
  | .more cont => Sample advance cont
  | .issue e b => Sample (grant e) b

def request : (s : Phase) → Input s → Request
  | .begin_ ..,x => x.val
  | .more _,x => x.val.g.r
  | .issue ..,x => x.val.r
def trial : (s : Phase) → Input s → Nat
  | .begin_ ..,_ => 0
  | .more _,x => x.val.level.width
  | .issue e _,x => width x.val.r e
def budget : (s : Phase) → Input s → Nat
  | .begin_ ..,_ => 67
  | .more _,x => x.val.level.count+2
  | .issue ..,_ => 1

def initial (r : Request) (e : Bool) : Input (.begin_ e (branch r)) := ⟨r,rfl⟩
def test (p : Probe) : Input (.more (advance p)) := ⟨p,rfl⟩
def ready (e : Bool) (g : Growing) : Input (.issue e (grant e g)) := ⟨g,rfl⟩

end Policy

end Reserve

end Vive.Core.Reference.Library.WordDeque
