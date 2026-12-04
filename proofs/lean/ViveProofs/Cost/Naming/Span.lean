-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Search

/-! A single increasing serial amortizes collisions across name prefixes. Each probe corresponds to a distinct name in the final occupied set. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

/-- A stem with a non-digit suffix delimits the decimal serial. -/
def Tagged (stem : String) := ∃ cs c, stem.toList = cs ++ [c] ∧ c.isDigit = false

def trailing (s : String) := String.mk (s.toList.reverse.takeWhile Char.isDigit).reverse

theorem digits (tag : Tagged stem) (n : Nat) : trailing (candidate stem n) = toString n := by
  obtain ⟨letters,c,eq,off⟩ := tag
  have good : ∀ a ∈ (toString n).toList.reverse, a.isDigit := by
    simpa using (Wire.Numeral.rendered n).digits
  unfold trailing
  change String.mk ((stem.toList ++ (toString n).toList).reverse.takeWhile Char.isDigit).reverse = _
  rw [eq,List.reverse_append,List.takeWhile_append_of_pos good,List.reverse_append]
  simp [off]

theorem same_index (h : Tagged a) (k : Tagged b) (eq : candidate a i = candidate b j) : i = j := by
  have dec := congrArg trailing eq
  rw [digits h,digits k] at dec
  apply serial (stem:=a)
  simp [candidate,dec]

def Covers (names : List String) (lo hi : Nat) :=
  ∀ n, lo ≤ n → n < hi → ∃ stem, Tagged stem ∧ candidate stem n ∈ names

theorem Covers.size (complete : Covers names lo hi) : hi ≤ lo + names.length := by
  generalize e : names.length = k
  induction k using Nat.strongRecOn generalizing lo names with
  | ind k ih =>
    by_cases done_ : hi ≤ lo
    · omega
    obtain ⟨s,tag,member⟩ := complete lo (by omega) (by omega)
    let others := names.erase (candidate s lo)
    have len : others.length = names.length - 1 := List.length_erase_of_mem member
    have has : 0 < names.length := List.length_pos_of_mem member
    have later : Covers others (lo+1) hi := by
      intro n left right
      obtain ⟨t,ok,key⟩ := complete n (by omega) right
      have ne : candidate t n ≠ candidate s lo := by intro eq; have := same_index ok tag eq; omega
      exact ⟨t,ok,(List.mem_erase_of_ne ne).mpr key⟩
    have result := ih others.length (by omega) later rfl
    omega

/-- An interval of probes through several prefixes. Every index
    names a distinct occupied key in the final dictionary. -/
structure Span (xs : Inventory) (i : Nat) (ys : Inventory) (j : Nat) (calls : Nat) : Prop where
  mono : i ≤ j
  keeps : ∀ n ∈ xs, n ∈ ys
  covers : Covers ys.toList i j
  size : ys.size ≤ xs.size + calls

theorem Span.empty (xs : Inventory) (i b : Nat) : Span xs i xs i b :=
  ⟨Nat.le_refl _,fun _ x=>x,fun _ h k=>(by omega),by omega⟩

theorem Span.le (s : Span xs i ys j c) (bounded : c ≤ d) : Span xs i ys j d :=
  ⟨s.mono,s.keeps,s.covers,Nat.le_trans s.size (Nat.add_le_add_left bounded _)⟩

theorem Span.plus (left : Span xs i ys j a) (right : Span ys j zs k b) : Span xs i zs k (a+b) := by
  obtain ⟨first,old,paid,size⟩ := left
  obtain ⟨last,new_,newPay,lastSize⟩ := right
  refine ⟨by omega,fun n h=>new_ n (old n h),?_,by omega⟩
  intro n start stop
  by_cases where_ : n < j
  · obtain ⟨stem,tag,mark⟩ := paid n start where_
    exact ⟨stem,tag,Std.HashSet.mem_toList.mpr (new_ _ (Std.HashSet.mem_toList.mp mark))⟩
  exact newPay n (by omega) stop

theorem Span.probes (h : Span xs i ys j built) : j-i ≤ xs.size + built := by
  have cap := h.covers.size
  rw [Std.HashSet.length_toList] at cap
  have limit := h.size
  omega

theorem Search.span {xs : Inventory} (tag : Tagged stem) (search : Search xs.contains stem i j) :
    Span xs i (xs.insert (candidate stem j)) (j+1) 1 := by
  have mono := search.mono
  refine ⟨by omega,fun n h=>by rw [Std.HashSet.mem_insert]; exact Or.inr h,?_,?_⟩
  · intro n before after_
    refine ⟨stem,tag,Std.HashSet.mem_toList.mpr ?_⟩
    rw [Std.HashSet.mem_insert]
    by_cases last : n = j
    · left; rw [last]; simp
    right
    exact Std.HashSet.mem_iff_contains.mpr (search.minimal before (by omega))
  rw [Std.HashSet.size_insert]
  split <;> omega

theorem request (tag : Tagged stem) (names : Inventory) (i : Nat) :
    let (j,name) := first names.contains stem i
    Span names i (names.insert name) (j+1) 1 := by
  obtain ⟨j,tr,_⟩ := finite (covered (start:=i) (stem:=stem) names)
  rw [tr.result]
  exact tr.span tag

end ViveProofs.Cost.Naming
