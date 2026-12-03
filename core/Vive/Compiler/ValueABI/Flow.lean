-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Machine

/-! Track original input indices through the worker's private scratch
slots. Incoming paths at a join retain only their common facts. -/
namespace Vive.Compiler.ValueABI
open Vive.Core Reference

abbrev Homes := Array (Option Atom)

def operand (homes : Homes) : Arg → Option Atom
  | .lit v => some (.constant v)
  | .reg i => homes[i]?.join

structure Knows (w : Words) (homes : Homes) (s : Slots) : Prop where
  size : homes.size = s.size
  cell : ∀ (i : Nat) a, homes[i]?.join = some a → s[i]? = some (some (.word (a.get w)))

theorem Knows.read (h : Knows w homes slots) (got : operand homes x = some a) :
    readArg slots x = .ok (a.get w) := by
  cases x with
  | lit v => cases got; rfl
  | reg i =>
    simp [readArg,liveAt,h.cell i _ got,bind,Except.bind,pure,Except.pure]

theorem Knows.put (h : Knows w homes slots) (i : Nat) (x : Atom) :
    Knows w (homes.set! i (some x)) (slots.set! i (some (.word (x.get w)))) := by
  refine ⟨by simp [h.size], fun j v hit => ?_⟩
  simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds, h.size] at hit ⊢
  split at hit <;> rename_i change_
  · simp [change_] at hit ⊢
    split at hit <;> simp_all
  · simp [change_, h.cell j v hit]

def common (left right : Homes) : Homes :=
  left.mapIdx fun i a => if a = right[i]?.join then a else none

private theorem both {l r : Homes} {i : Nat} (hit : (common l r)[i]?.join = some a) :
    l[i]?.join = some a ∧ r[i]?.join = some a := by
  rw [common,Array.getElem?_mapIdx] at hit
  cases h : l[i]? with
  | none => simp [h] at hit
  | some v =>
    rw [h] at hit
    change (if v = r[i]?.join then v else none) = some a at hit
    split at hit
    · exact ⟨hit, (‹v = r[i]?.join›).symm.trans hit⟩
    · contradiction

theorem Knows.left (h : Knows w l s) : Knows w (common l r) s :=
  ⟨by simpa [common] using h.size, fun i a yes => h.cell i a (both yes).1⟩

theorem Knows.right (same : l.size = r.size) (h : Knows w r s) : Knows w (common l r) s :=
  ⟨by simpa [common,same] using h.size, fun i a yes => h.cell i a (both yes).2⟩

structure Cursor where
  pc : Nat
  homes : Homes

def Arrives (q : CheckedProc) (w : Words) (start stop : Cursor) (events : List Event) :=
  ∀ slots, Knows w start.homes slots →
    ∃ out, Path q ⟨start.pc,slots⟩ events ⟨stop.pc,out⟩ ∧ Knows w stop.homes out

def Rejects (q : CheckedProc) (w : Words) (start : Cursor) (events : List Event) :=
  ∀ slots, Knows w start.homes slots →
    ∃ stop, Path q ⟨start.pc,slots⟩ events stop ∧ q.code[stop.pc]? = some (.ret false)

theorem Arrives.then_ (a : Arrives q w s t xs) (b : Arrives q w t u ys) : Arrives q w s u (xs++ys) := by
  intro _ h
  obtain ⟨_,first,h⟩ := a _ h
  obtain ⟨_,then_,h⟩ := b _ h
  exact ⟨_,first.append then_,h⟩

theorem Arrives.refused (a : Arrives q w s t xs) (b : Rejects q w t ys) : Rejects q w s (xs++ys) := by
  intro _ h
  obtain ⟨_,first,h⟩ := a _ h
  obtain ⟨_,then_,h⟩ := b _ h
  exact ⟨_,first.append then_,h⟩

def Silent (q : CheckedProc) (s t : Cursor) := ∀ w, Arrives q w s t []

theorem Silent.refl : Silent q s s := fun _ _ h => ⟨_,.refl,h⟩

theorem Silent.then_ (a : Silent q s t) (b : Silent q t v) : Silent q s v :=
  fun w => Arrives.then_ (a w) (b w)

variable {q : CheckedProc} {s : Cursor}

theorem Silent.jump (site : q.code[s.pc]? = some (.jump pc)) :
    Silent q s ⟨pc,s.homes⟩ := fun _ _ h => ⟨_,.one (.jump site),h⟩

theorem Silent.copy (site : q.code[s.pc]? = some (.step (.set i arg) y n))
    (local_ : q.decl.args.length ≤ i) (get : operand s.homes arg = some a) :
    Silent q s ⟨y, s.homes.set! i (some a)⟩ :=
  fun _ _ h => ⟨_,.one (.copy site local_ (h.read get)),h.put i a⟩

theorem Silent.bias (site : q.code[s.pc]? = some (.step (.bin .xor i a b) y n))
    (local_ : q.decl.args.length ≤ i)
    (get : operand s.homes a = some (.word index)) (key : operand s.homes b = some (.constant sign)) :
    Silent q s ⟨y, s.homes.set! i (some (.biased index))⟩ :=
  fun _ _ h => ⟨_,.one (.xor site local_ (h.read get) (h.read key)),h.put i (.biased index)⟩

theorem Silent.left (s : Cursor) (r : Homes) : Silent q s ⟨s.pc,common s.homes r⟩ :=
  fun _ _ h => ⟨_,.refl,h.left⟩

theorem Silent.right (s : Cursor) (l : Homes) (same : l.size = s.homes.size) :
    Silent q s ⟨s.pc,common l s.homes⟩ := fun _ _ h => ⟨_,.refl,h.right same⟩

def Branch (q : CheckedProc) (s : Cursor) (t : Test) (yes no : Cursor) :=
  ∀ w, Arrives q w s (if t.run w then yes else no) [t.event w]

theorem Branch.test (site : q.code[s.pc]? = some (.step (.cmp op a b) y n))
    (left : operand s.homes a = some x) (right : operand s.homes b = some z) :
    Branch q s ⟨op,x,z⟩ ⟨y,s.homes⟩ ⟨n,s.homes⟩ := by
  intro w slots state
  have path := Path.one (Step.test site (state.read left) (state.read right))
  by_cases pass : op.eval (x.get w) (z.get w) = true <;>
    simp only [Test.run,pass,if_true,if_false] at path ⊢ <;> exact ⟨_,path,state⟩

theorem Branch.after (a : Silent q s mid) (b : Branch q mid t y n) : Branch q s t y n :=
  fun w => Arrives.then_ (a w) (b w)

end Vive.Compiler.ValueABI
