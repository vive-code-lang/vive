-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Commands

/-! A transfer has two managed lists under one allocation policy
    and memory. A sufficient destination reservation lets the
    selected endpoint move across without any new allocation. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Transfer
def under (src target : Owned) := {target with mem:=src.mem,policy:=src.policy}
structure Pair where
  src : Owned
  dst : Owned
  policy : dst.policy=src.policy
  memory : dst.mem=src.mem
def pair (a b : Owned) : Pair := ⟨a,under a b,rfl,rfl⟩
namespace Pair
def flip (x : Pair) : Pair := ⟨x.dst,x.src,x.policy.symm,x.memory.symm⟩
def left (x : Pair) (a : Owned) := pair a x.dst
def right (x : Pair) (a : Owned) := (pair a x.src).flip
def item (x : Pair) (b : Bool) := (pick b x.src.contents).getD default
def dst_ (x : Pair) (b : Bool) := x.dst.push (!b) (x.item b)
def move (x : Pair) (b : Bool) := pair (x.src.pop b) (x.dst_ b)
def step (x : Pair) (b : Bool) : Nat → Pair
  | 0 => x | n+1 => step (x.move b) b n
def fits (x : Pair) (n : Nat) := n≤x.src.length ∧ x.dst.length+n≤x.dst.arena.cap
variable {x : Pair}
theorem room (h : x.fits (n+1)) : x.dst.enough := by apply Owned.stock; have := h.2; omega
theorem admits (h : x.fits (n+1)) : x.dst.available := (Owned.supplies _ (room h)).2
theorem occupied (h : x.fits (n+1)) (b : Bool) : pick b x.src.contents=some (x.item b) := by
  have pos : x.src.contents≠[] := by
    intro z
    have s := h.1
    have eq : x.src.length=x.src.contents.length := by simp [Owned.length,Owned.contents]
    rw [eq,z] at s; simp at s
  unfold item
  cases k : pick b x.src.contents
  · cases b <;> simp [pick,orient,pos] at k
  · rfl
theorem accepts (h : x.fits (n+1)) : (x.move b).fits n := by
  obtain ⟨capacity,_⟩ := x.dst.fits_ (room h) (!b) (x.item b)
  have count := x.dst.count (admits h) (!b) (x.item b)
  have left := x.src.pop_count b
  obtain ⟨enough,total⟩ := h
  change n≤(x.src.pop b).length ∧ (x.dst.push (!b) (x.item b)).length+n ≤ (x.dst.push (!b) (x.item b)).arena.cap
  omega
theorem step_mem (x : Pair) (n : Nat) (b : Bool) : (x.step b n).src.mem=x.src.mem := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [step,ih]; rfl
theorem forward (x : Pair) (b : Bool) :
    orient b (x.move b).src.contents=(orient b x.src.contents).tail := by
  change orient b (x.src.pop b).contents=_
  simp only [Owned.contents,Owned.pop_items,←rests]
  cases b <;> simp only [orient,rest,Bool.false_eq_true,↓reduceIte,List.reverse_reverse]
theorem receives (x : Pair) (b : Bool) (h : x.fits (n+1)) :
    orient b (x.move b).dst.contents=orient b x.dst.contents++[x.item b] := by
  change orient b (x.dst.push (!b) (x.item b)).contents=_
  rw [Owned.inserted _ (admits h)]
  cases b <;> simp [orient,attachEnd]
theorem sequence (x : Pair) (b : Bool) (n : Nat) (h : x.fits n) :
    orient b (x.step b n).src.contents=(orient b x.src.contents).drop n ∧
    orient b (x.step b n).dst.contents=orient b x.dst.contents++(orient b x.src.contents).take n := by
  induction n generalizing x with
  | zero => simp [step]
  | succ n ih =>
    obtain ⟨s,d⟩ := ih (x.move b) (accepts h)
    rw [forward] at s d
    rw [receives x b h] at d
    have item := occupied h b
    unfold pick at item
    obtain ⟨tail,p⟩ : ∃ tail,orient b x.src.contents=x.item b::tail := by
      cases e : orient b x.src.contents <;> simp_all
    simp only [step,s,d,p]; simp
end Pair

def bit (b : Bool) : UInt64 := if b then 1 else 0
def src (p : Pair) := some p.src.arena.pack
def dst (p : Pair) := some p.dst.arena.pack
def pairSlots (p : Pair) := #[src p,dst p]
def one (p : Pair) (b : Bool) := #[src p,dst p,word (bit b)]
def args (p : Pair) (b : Bool) (n : Nat) := #[src p,dst p,word n.toUInt64,word (bit b)]
structure Request where
  pair : Pair
  reverse : Bool
  n : Nat
  ready : pair.fits n
def spec (x : Request) : Adapter.Call :=
  ⟨args x.pair x.reverse x.n,x.pair.src.mem,x.pair.src.policy,x.n,true,
    args (x.pair.step x.reverse x.n) x.reverse x.n,x.pair.src.mem⟩
end Transfer
end Linked

end Vive.Core.Reference.Library.Collection
