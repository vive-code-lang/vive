-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import ViveProofs.Parser.Headers.Origin

/-! Each dimension replacement begins at a symbolic array count after
    a comma or an opening bracket. Earlier tokens survive verbatim.
    In particular, the initial declaration token and its position
    survive in headers with or without the visibility prefix. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Surface (Token)
open Vive.Surface.Frame (TypeNames)
open Vive.Source.Headers (Context dimensionTokens dimensionUses)
namespace Dimensions
open Vive.Surface.Frame.Dimension
open Parser.Headers (Initial spelling)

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

theorem candidates (ts : Array Token) (n : Nat) : ∀ x ∈ dimensionUses ts n, Candidate ts x := by
  simp only [dimensionUses,Std.Range.forIn_eq_forIn_range']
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

theorem preserved {i : Nat} (hit : (ts : Array Token)[i]? = some t)
    (before : ∀ n u, u ∈ dimensionUses ts n → i < u.1) : (dimensionTokens env ts)[i]? = some t := by
  simp only [dimensionTokens,←Array.forIn_toList]
  apply finish hit
  apply loop (Kept i t) (.inl rfl)
  rintro ⟨j,n⟩ mem s keep
  dsimp only
  split
  · exact pushed keep hit (before _ _ (Array.mem_toList_iff.mp mem)) _ _
  · exact keep

theorem before_start {i : Nat} (hit : (ts : Array Token)[i]? = some t) (none_ : ∀ j < i, ts[j]!.text ∉ [",","["]) :
    (dimensionTokens env ts)[i]? = some t := by
  apply preserved hit
  intro n u mem
  obtain ⟨j,start,eq,_⟩ := candidates ts n u mem
  by_cases hi : i < u.1
  · exact hi
  exact (none_ j (by omega) start).elim

theorem initial (h : Initial ts x) : Initial (dimensionTokens env ts) x := by
  have first {t : Token} (hit : ts[0]? = some t) : (dimensionTokens env ts)[0]? = some t := before_start hit (by simp)
  rcases h with ⟨hit,no⟩ | ⟨pub,hit⟩
  · exact .inl ⟨first hit,no⟩
  obtain ⟨p,at_,word⟩ := Option.map_eq_some.mp pub
  refine .inr ⟨by simp [Parser.Headers.Direct.word,first at_,word],before_start hit ?_⟩
  intro j hi
  rw [show j = 0 by omega,getElem!_def,at_]
  simp [word]

end Dimensions

end ViveProofs.CoreSyntax.Headers
