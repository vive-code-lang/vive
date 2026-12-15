-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers.Dimensions
import ViveProofs.Except
import ViveProofs.Parser.Layout.Sites

/-! Each dimension replacement begins at a symbolic array count after
    an approved array head or bracket suffix. Earlier tokens survive verbatim.
    In particular, the initial declaration token and its position
    survive in headers with or without the visibility prefix. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Surface (Token)
open Vive.Surface.Frame (TypeNames)
open Vive.Surface.Frame.RowBinding (typedCounts typeShape argumentSites layoutTypes)
open Vive.Source.Headers (dimensionTokens)
namespace Dimensions
open Vive.Surface.Frame.Dimension
open Vive.Surface.Frame.Logical.Rows (arrayHead)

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

private abbrev Collect := MProd (List (Option Nat)) (Array Count)
private def Heads (ts : Array Token) (os : List (Option Nat)) := ∀ p, some p ∈ os → arrayHead ts[p]!.text

private theorem opened (h : Heads ts os) (j : Nat) : Heads ts ((if arrayHead ts[j]!.text then some j else none)::os) := by
  intro p mem
  simp only [List.mem_cons] at mem
  rcases mem with hd | old
  · split at hd <;> simp_all
  · exact h p old

private theorem dropped (h : Heads ts os) (k : Nat) : Heads ts (os.drop k) := fun p m => h p (List.mem_of_mem_drop m)

def Candidate (ts : Array Token) (c : Count) : Prop :=
  ∃ i, c.first = i+1 ∧ stop? ts (i+1) (ts[i]!.text == "[") = some c.stop ∧
    (ts[i]!.text = "[" ∧ c.owner = i+1 ∨ ts[i]!.text = "," ∧ arrayHead ts[c.owner]!.text)

private def Recorded (ts : Array Token) (s : Collect) :=
  Heads ts s.1 ∧ ∀ x ∈ s.2, Candidate ts x

private theorem added (old : Recorded ts s) (start : ts[i]!.text ∈ [",","["])
    (owner : (if ts[i]!.text == "[" then some (i+1) else s.1.headD none) = some p)
    (stop : stop? ts (i+1) (ts[i]!.text == "[") = some j) :
    Recorded ts ⟨s.1,s.2.push ⟨i+1,j,p⟩⟩ := by
  refine ⟨old.1,?_⟩
  intro u mem
  rcases Array.mem_push.mp mem with prev | rfl
  · exact old.2 _ prev
  refine ⟨i,rfl,stop,?_⟩
  by_cases suffix : ts[i]!.text = "["
  · simp [suffix] at owner
    subst p
    exact .inl ⟨suffix,rfl⟩
  have comma : ts[i]!.text = "," := by simpa [suffix] using start
  have head : some p ∈ s.1 := by
    simp [suffix] at owner
    cases xs : s.1 <;> simp_all
  exact .inr ⟨comma,old.1 _ head⟩

private theorem collect {xs : List Nat} {f : Nat → Collect → Id (ForInStep Collect)}
    (each : ∀ x ∈ xs, ∀ s, Recorded ts s → Recorded ts (state (f x s))) :
    ∀ u ∈ (forIn xs (⟨[],#[]⟩ : Collect) f).run.2, Candidate ts u :=
  (loop (Recorded ts) (by simp [Recorded,Heads]) each).2

theorem candidates (ts : Array Token) {suffixes : Bool} {body : Nat} :
    ∀ x ∈ uses ts suffixes body, Candidate ts x := by
  simp only [uses,Std.Range.forIn_eq_forIn_range']
  apply collect
  intro i _ s h
  dsimp only
  repeat' first
    | exact h
    | exact ⟨opened h.1 _,h.2⟩
    | exact ⟨dropped h.1 _,h.2⟩
    | exact added h (by simp_all) (by assumption) (by assumption)
    | split

theorem typed_iff : c ∈ typedCounts ts deeper header kind ↔ c ∈ uses ts ∧
    (header = ts.size ∨ c.owner < header ∨
      (∃ r ∈ layoutTypes ts kind, r.1 ≤ c.owner ∧ c.owner < r.2) ∨
      (header = 0 ∨ ts[c.first]!.line = ts[c.stop]!.line) ∧
        (argumentSites (typeShape ts (uses ts)) header deeper)[c.owner]?.getD false) := by
  by_cases empty : (uses ts).isEmpty
  · simp [typedCounts,Array.isEmpty_iff.mp empty]
  by_cases full : header = ts.size
  · simp [typedCounts,full]
  simp only [typedCounts,beq_iff_eq,Bool.or_eq_true,full,empty,false_or,Bool.false_eq_true,↓reduceIte]
  split
  · rename_i all
    constructor
    · intro h
      have direct := Array.all_eq_true_iff_forall_mem.mp all c h
      simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true] at direct
      exact ⟨h,direct.imp_right Or.inl⟩
    · exact And.left
  · simp [and_assoc,or_assoc]

private theorem replay {xs : List α} {f : α → σ → Except ε (ForInStep σ)}
    {g : α → σ → Id (ForInStep σ)}
    (same : ∀ x st step, f x st = .ok step → g x st = step)
    (ok : forIn xs init f = .ok y) : (forIn xs init g) = y := by
  induction xs generalizing init with
  | nil => exact Except.ok.inj ok
  | cons x xs ih =>
    rw [List.forIn_cons] at ok ⊢
    obtain ⟨step,e,next⟩ := except_bind_ok_iff.mp ok
    rw [same x init step e]
    cases step
    · exact Except.ok.inj next
    · exact ih next

theorem substitute_ok {ts : Array Token} {counts : Array Count} {read : Array Token → Except ε (Option String)}
    (ok : substitute ts counts read = .ok ys) :
    Id.run (substitute ts counts fun c => (read c).toOption.join) = ys := by
  simp only [substitute,←Array.forIn_toList] at ok ⊢
  obtain ⟨st,h,eq⟩ := except_bind_ok_iff.mp ok
  rw [replay _ h]
  · exact Except.ok.inj eq
  · intro c acc step res
    split at res
    next mark =>
      simp only [if_pos mark]
      exact Except.ok.inj res
    next count =>
      simp only [if_neg count]
      obtain ⟨v,readV,next⟩ := except_bind_ok_iff.mp res
      rw [readV]
      cases v <;> exact Except.ok.inj next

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
    (before : ∀ u ∈ uses ts, i < u.first) (deeper : Bool) (header : Nat) (read : Array Token → Option String) :
    (Id.run (substitute ts (typedCounts ts deeper header kind) read))[i]? = some t := by
  simp only [substitute,←Array.forIn_toList]
  apply finish hit
  apply loop (Kept i t) (.inl rfl)
  rintro ⟨j,n,owner⟩ mem s keep
  dsimp only
  split <;> cases read (ts.extract j n) <;> first
    | exact keep
    | exact pushed keep hit (before _ (typed_iff.mp (Array.mem_toList_iff.mp mem)).1) _ _

theorem preserved {i : Nat} (hit : (ts : Array Token)[i]? = some t)
    (before : ∀ u ∈ uses ts, i < u.first) : (dimensionTokens env ts)[i]? = some t :=
  kept hit before _ _ _

private theorem inside (h : Candidate ts u) : u.first < ts.size := by
  obtain ⟨j,eq,stop,_⟩ := h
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

theorem sites {ts : Array Token} (src : Sites p ts.toList) (deeper : Bool) (header : Nat) (read : Array Token → Option String) :
    Sites p (Id.run (substitute ts (typedCounts ts deeper header kind) read)).toList := by
  simp only [substitute,←Array.forIn_toList]
  apply finish_sites src
  apply loop (fun s : Rewrite => Sites p s.1.toList) (by simp)
  rintro ⟨j,stop,owner⟩ mem s keep
  dsimp only
  split <;> cases read (ts.extract j stop) <;> try exact keep
  all_goals
    have at_ := src.item (inside (candidates ts _ (typed_iff.mp (Array.mem_toList_iff.mp mem)).1))
    simp only [state,Array.push_toList,Array.toList_append,Sites.append,Sites.cons,Sites.nil,and_true]
    exact ⟨⟨keep,src.extract _ _⟩,at_⟩

theorem before_start {i : Nat} (hit : (ts : Array Token)[i]? = some t) (none_ : ∀ j < i, ts[j]!.text ∉ [",","["]) :
    (dimensionTokens env ts)[i]? = some t := by
  apply preserved hit
  intro u mem
  obtain ⟨j,eq,_,head⟩ := candidates ts u mem
  have start : ts[j]!.text ∈ [",","["] := by rcases head with h|h <;> simp [h.1]
  by_cases hi : i < u.first
  · exact hi
  exact (none_ j (by omega) start).elim

end Dimensions

end ViveProofs.CoreSyntax.Headers
