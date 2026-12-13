-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers.Dimensions
import ViveProofs.Parser.Layout.Sites

/-! Each dimension replacement begins at a symbolic array count after
    a comma or an opening bracket. Earlier tokens survive verbatim.
    In particular, the initial declaration token and its position
    survive in headers with or without the visibility prefix. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Surface (Token)
open Vive.Surface.Frame (TypeNames)
open Vive.Source.Headers (dimensionTokens)
namespace Dimensions
open Vive.Surface.Frame.Dimension

abbrev Use := Nat × Nat

def Candidate (ts : Array Token) (u : Use) : Prop :=
  ∃ i, ts[(i : Nat)]!.text ∈ [",","["] ∧ u.1 = i+1 ∧ stop? ts (i+1) (ts[i]!.text == "[") = some u.2

private def state : ForInStep α → α
  | .yield s | .done s => s

private theorem loop {xs : List α} {f : α → σ → Id (ForInStep σ)} (P : σ → Prop) (base : P init)
    (each : ∀ x ∈ xs, ∀ s, P s → P (state (f x s))) : P (forIn xs init f).run := by
  induction xs generalizing init with
  | nil => exact base
  | cons x xs ih =>
    have current := each x (by simp) init base
    rw [List.forIn_cons]
    cases eq : f x init <;> rw [eq] at current
    · exact current
    · exact ih current (fun x m => each x (.tail _ m))

private abbrev Collect := MProd (List Bool) (Array Use)
private def Recorded (ts : Array Token) (s : Collect) := ∀ x ∈ s.2, Candidate ts x

private theorem added (old : Recorded ts s) (start : ts[i]!.text ∈ [",","["])
    (end_ : stop? ts (i+1) (ts[i]!.text == "[") = some j) : Recorded ts ⟨s.1,s.2.push (i+1,j)⟩ := by
  intro u mem
  rcases Array.mem_push.mp mem with prev|rfl
  · exact old _ prev
  · exact ⟨i,start,rfl,end_⟩

theorem candidates (ts : Array Token) (n : Nat) : ∀ x ∈ uses ts n, Candidate ts x := by
  simp only [uses,Std.Range.forIn_eq_forIn_range']
  apply loop (Recorded ts) (by simp [Recorded])
  intro i _ s h
  dsimp only
  repeat' first | exact h | exact added h (by simp_all) (by assumption) | split

private abbrev Rewrite := MProd (Array Token) Nat
private def Kept (i : Nat) (t : Token) (s : Rewrite) := s = ⟨#[],0⟩ ∨ s.1[i]? = some t

private theorem pushed (h : Kept i t s) (hit : (ts : Array Token)[i]? = some t) (before : i < j) (next : Token) (n : Nat) :
    Kept i t ⟨(s.1 ++ ts.extract s.2 j).push next,n⟩ := by
  have live := (Array.getElem?_eq_some_iff.mp hit).1
  have left : (s.1 ++ ts.extract s.2 j)[i]? = some t := by
    rcases h with rfl | left
    · simpa [Array.getElem?_extract,live,show i < min j ts.size by omega] using hit
    · rwa [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp left).1]
  apply Or.inr
  rw [Array.getElem?_push,if_neg (Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp left).1)]
  exact left

private theorem finish (hit : (ts : Array Token)[i]? = some t) (keep : Kept i t st) :
    (if st.2 == 0 then ts else st.1 ++ ts.extract st.2 ts.size)[i]? = some t := by
  split
  · exact hit
  rcases keep with rfl|keep
  · contradiction
  rwa [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp keep).1]

theorem kept {i : Nat} (hit : (ts : Array Token)[i]? = some t)
    (before : ∀ n u, u ∈ uses ts n → i < u.1) (n : Nat) (read : Nat → Array Token → Option String) :
    (Id.run (substitute ts n read))[i]? = some t := by
  simp only [substitute,←Array.forIn_toList]
  apply finish hit
  apply loop (Kept i t) (.inl rfl)
  rintro ⟨j,n⟩ mem s keep
  dsimp only
  cases read j (ts.extract j n)
  · exact keep
  · exact pushed keep hit (before _ _ (Array.mem_toList_iff.mp mem)) _ _

theorem preserved {i : Nat} (hit : (ts : Array Token)[i]? = some t)
    (before : ∀ n u, u ∈ uses ts n → i < u.1) : (dimensionTokens env ts)[i]? = some t :=
  kept hit before _ _

private theorem inside (h : Candidate ts u) : u.1 < ts.size := by
  obtain ⟨j,_,eq,stop⟩ := h
  rw [eq]
  by_cases live : j+1 < ts.size
  · exact live
  · have empty : ts.size - (j+1) = 0 := by omega
    simp [stop?,Std.Range.forIn_eq_forIn_range',empty] at stop
    cases stop

open Parser.Layout (Sites)

private theorem finish_sites {ts : Array Token} {s : Rewrite} (src : Sites p ts.toList) (h : Sites p s.1.toList) :
    Sites p (if s.2 == 0 then ts else s.1 ++ ts.extract s.2 ts.size).toList := by
  split
  · exact src
  · simp only [Array.toList_append,Sites.append]
    exact ⟨h,src.extract _ _⟩

theorem sites {ts : Array Token} (src : Sites p ts.toList) (n : Nat) (read : Nat → Array Token → Option String) :
    Sites p (Id.run (substitute ts n read)).toList := by
  simp only [substitute,←Array.forIn_toList]
  apply finish_sites src
  apply loop (fun s : Rewrite => Sites p s.1.toList) (by simp)
  rintro ⟨j,stop⟩ mem s keep
  dsimp only
  cases read j (ts.extract j stop)
  · exact keep
  · have at_ := src.item (inside (candidates ts n (j,stop) (Array.mem_toList_iff.mp mem)))
    simp only [state,Array.push_toList,Array.toList_append,Sites.append,Sites.cons,Sites.nil,and_true]
    exact ⟨⟨keep,src.extract _ _⟩,at_⟩

theorem before_start {i : Nat} (hit : (ts : Array Token)[i]? = some t) (none_ : ∀ j < i, ts[j]!.text ∉ [",","["]) :
    (dimensionTokens env ts)[i]? = some t := by
  apply preserved hit
  intro n u mem
  obtain ⟨j,start,eq,_⟩ := candidates ts n u mem
  by_cases hi : i < u.1
  · exact hi
  exact (none_ j (by omega) start).elim

end Dimensions

end ViveProofs.CoreSyntax.Headers
