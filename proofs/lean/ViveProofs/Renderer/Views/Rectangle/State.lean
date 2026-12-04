-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Check
import ViveProofs.Renderer.Views.Rectangle.Heap
import ViveProofs.Renderer.Views.Affine.State

/-! Point writes preserve the captured views and limits. The
    final symbolic slots determine every other changed value. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle
open Paint (slot)
variable {q : Plan} {j : Job} {s u : Slots} {vars : Vars} {x : Point} {orig : Heap}

structure Fixed (q : Plan) (vars : Vars) (j : Job) (s : Slots) : Prop where
  size : vars.length ≤ s.size
  rows : word q.rows vars s = some j.rows
  cols : word q.cols vars s = some j.cols
  src : port vars s false q.input = some j.src
  dst : port vars s true q.output = some j.dst

theorem key (h : target q vars v = some i) : word? vars v = some i := (Option.filter_eq_some.mp h).1

theorem bound (h : target q vars v = some i) (width : vars.length ≤ s.size) : i < s.size := Nat.lt_of_lt_of_le (word_bound (key h)) width

@[simp] theorem written (b : i<s.size) : readWord (slot s i a) i = some a := by simp [slot,readWord,b]

@[simp] theorem other (ne : i ≠ k) : readWord (slot s i a) k = readWord s k := by simp [slot,readWord,ne]

private theorem word_ne (ne : some i ≠ word? vars v) : word v vars (slot s i a) = word v vars s := by
  unfold word C.Views.Affine.Key.get
  cases h : word? vars v <;> simp [h] at ne ⊢
  exact other ne

private theorem port_ne {v : Option Port} (ne : some i ≠ v.bind (fun b : Port => view? vars b.view edit)) :
    port vars (slot s i a) edit v = port vars s edit v := by
  cases v
  · rfl
  · rename_i p
    cases e : view? vars p.view edit <;> simp [port,getView,e] at ne ⊢
    simp [readView,slot,ne]

theorem Fixed.update (h : Fixed q vars j s) (neq : some i ∉ protectedKeys q vars) : Fixed q vars j (slot s i a) := by
  simp only [decide_eq_true_eq,protectedKeys,List.mem_cons,List.not_mem_nil,or_false,not_or] at neq
  exact ⟨by simpa [slot] using h.size, (word_ne neq.1).trans h.rows,(word_ne neq.2.1).trans h.cols,
    (port_ne neq.2.2.1).trans h.src,(port_ne neq.2.2.2).trans h.dst⟩

def Outside (env : C.Views.Rectangle.Env) (basis s : Slots) := ∀ i, env.lookup i = none → s[i]? = basis[i]?

structure Board (q : Plan) (vars : Vars) (j : Job) (basis s : Slots) (final_ : Context) : Prop extends Fixed q vars j s where
  limit : s.size = basis.size
  frame : Outside final_.slots basis s

theorem Board.update (h : Board q vars j basis s f) (dst : some i ∉ protectedKeys q vars) (live : f.slots.lookup i ≠ none) :
    Board q vars j basis (slot s i a) f := by
  refine ⟨h.toFixed.update dst,by simpa [slot] using h.limit,?_⟩
  intro k test_
  have ne : i ≠ k := by intro eq; subst i;contradiction
  simpa [slot,ne] using h.frame k test_

theorem Board.write (h : Board q vars j basis s f) (dst : target q vars v = some i) (live : f.slots.lookup i ≠ none) :
    Board q vars j basis (slot s i a) f :=
  h.update (of_decide_eq_true (Option.filter_eq_some.mp dst).2) live

def Aligned (q : Plan) (j : Job) (orig : Heap) (x : Point) (env : C.Views.Rectangle.Env) (s : Slots) :=
  ∀ i arg, env.lookup i = some arg → readWord s i = some (AtomVal q j orig x arg)

theorem Aligned.set (h : Aligned q j orig x env s) (b : i<s.size) :
    Aligned q j orig x ((i,v)::env) (slot s i (AtomVal q j orig x v)) := by
  intro k f pos
  by_cases same : k=i
  · subst k; simp at pos; cases pos;exact written b
  · simp [List.lookup,beq_eq_false_iff_ne.mpr same] at pos
    rw [other (Ne.symm same)];exact h _ _ pos

theorem agree (s_ : Board q vars j basis s f) (u_ : Board q vars j basis u f)
    (a : Aligned q j orig x f.slots s) (b : Aligned q j orig x f.slots u) : s=u := by
  apply Array.ext (s_.limit.trans u_.limit.symm)
  intro i hi hk
  have h : s[i]?=u[i]? := by
    cases val : f.slots.lookup i with
    | none => exact (s_.frame _ val).trans (u_.frame _ val).symm
    | some v =>
      have l := a _ _ val
      have r := b _ _ val
      unfold readWord at l r
      split at l <;> try contradiction
      split at r <;> try contradiction
      simp_all
  simpa [hi,hk] using h

@[simp] theorem rowValue : AtomVal q j orig x row = x.row.toUInt64 := by simp [AtomVal,row,Linear.index]
@[simp] theorem colValue : AtomVal q j orig x col = x.col.toUInt64 := by simp [AtomVal,col,Linear.index]
@[simp] theorem nextValue : AtomVal q j orig x C.Views.Rectangle.next = (x.col+1).toUInt64 := by simp [AtomVal,C.Views.Rectangle.next,Linear.index]

theorem aligned (h : readWord s i = some x.row.toUInt64) (k_ : readWord s k = some x.col.toUInt64) :
    Aligned q j orig x (Context.start i k).slots s := by
  intro u a hit
  by_cases e : u = k
  · subst u; simp [Context.start] at hit; cases hit; simpa using k_
  · by_cases t : u = i
    · subst u; simp [Context.start,List.lookup,beq_eq_false_iff_ne.mpr e] at hit;cases hit; simpa using h
    · simp [Context.start,List.lookup,beq_eq_false_iff_ne.mpr e,beq_eq_false_iff_ne.mpr t] at hit

end ViveProofs.Renderer.Views.Rectangle
