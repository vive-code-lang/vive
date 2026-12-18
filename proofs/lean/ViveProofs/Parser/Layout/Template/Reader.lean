-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Template.Joined

/-! The body template is the ordered sequence of single tokens and
    maximal interpolated names. Each output retains the original
    leading site and combines private marks across its input interval. -/
namespace ViveProofs.Parser.Layout.Template
open Vive.Surface
open Vive.Surface.Frame.Template
open Vive.Surface.Frame (rowTemplate)

def spanToken (ts : Array Token) (i j : Nat) :=
  {ts[i]! with text := spelling ts i j, role := joinedRole ts i j,
               lexical := ts[i]!.lexical && j == i+1, width := ts[i]!.widthThrough ts[j-1]!}

inductive Entry (ts : Array Token) (i : Nat) : Nat → Token → Prop
  | plain (fit : i < ts.size) (ordinary : ¬ Starts ts i) : Entry ts i (i+1) ts[i]!
  | name (start : Starts ts i) (rest : Joined ts i j) : Entry ts i j (spanToken ts i j)

theorem Entry.bounds (e : Entry ts i j t) : i < j ∧ j ≤ ts.size := by
  cases e with
  | plain live => exact ⟨by omega,live⟩
  | name _ h => exact h.bounds

theorem Entry.origin (e : Entry ts i j t) : t = spanToken ts i j := by
  cases e with
  | plain live => simp [spanToken,single live,joinedRole,Token.widthThrough,Token.endColumn,Nat.add_sub_cancel_left]
  | name => rfl

theorem Entry.position (e : Entry ts i j t) (lo : i ≤ k) (hi : k < j) :
    ts[k]!.line = ts[i]!.line ∧ ts[k]!.column = ts[i]!.column + extent ts i k := by
  cases e with
  | plain =>
    have same : k=i := by omega
    simp [same,extent]
  | name _ span => exact span.position lo hi

theorem Entry.read (e : Entry ts i j t) : entry ts i = (j,t) := by
  unfold entry
  cases e with
  | plain _ no => simp [mt starts_iff.mp no]
  | name start span => simp [starts_iff.mpr start,span.read,spanToken]

theorem Entry.exists_ (ts : Array Token) (live : i < ts.size) : ∃ j t, Entry ts i j t := by
  by_cases ready : starts ts i
  · obtain ⟨j,span⟩ := Joined.exists_ ts live
    exact ⟨j,_,.name (starts_iff.mp ready) span⟩
  · exact ⟨_,_,.plain live (mt starts_iff.mpr ready)⟩

inductive Rejoin (ts : Array Token) : Nat → List Token → Prop
  | done : Rejoin ts ts.size []
  | more (head : Entry ts i j t) (rest : Rejoin ts j tail) : Rejoin ts i (t :: tail)

theorem Rejoin.exists_ (ts : Array Token) (fit : i ≤ ts.size) : ∃ xs, Rejoin ts i xs := by
  by_cases live : i<ts.size
  · obtain ⟨j,t,e⟩ := Entry.exists_ ts live
    have ⟨rise,hi⟩ := e.bounds
    obtain ⟨xs,rest⟩ := Rejoin.exists_ ts hi
    exact ⟨_,.more e rest⟩
  · have eq : i=ts.size := by omega
    exact ⟨[],eq ▸ .done⟩
termination_by ts.size-i

theorem Rejoin.read (h : Rejoin ts i xs) (acc : Array Token) : (walk ts i acc).toList = acc.toList ++ xs := by
  induction h generalizing acc with
  | done => rw [walk,dif_neg (by omega)]; simp
  | more e _ ih =>
    have bounds := e.bounds
    rw [walk,dif_pos (by omega),e.read]
    simp [ih,List.append_assoc]

theorem Rejoin.unique (a : Rejoin ts i xs) (b : Rejoin ts i ys) : xs=ys :=
  (a.read #[]).symm.trans (b.read #[])

private theorem untouched (skip : ¬ts.any (fun t => t.text == "{" || suppliedQuote t) = true) : ¬ Starts ts i := by
  intro hit
  have one : ∃ j, Selection ts j :=
    match hit with
    | .inl h => ⟨i,h⟩
    | .inr g => ⟨i+1,g.2.1⟩
  obtain ⟨j,h⟩ := one
  apply skip
  apply Array.any_eq_true.mpr
  rcases h with h | h
  · have bound := h.bound
    have valid : j < ts.size := by omega
    refine ⟨j,valid,?_⟩
    rw [←getElem!_pos ts j valid,h.left]
    simp
  · have valid : j < ts.size := by
      by_cases live : j < ts.size
      · exact live
      · rw [getElem!_neg ts j live] at h
        contradiction
    refine ⟨j,valid,?_⟩
    rw [←getElem!_pos ts j valid,h]
    simp

private theorem skipped (ts : Array Token) (fit : i ≤ ts.size) (skip : ¬ts.any (fun t => t.text == "{" || suppliedQuote t) = true) :
    Rejoin ts i (ts.toList.drop i) := by
  by_cases live : i<ts.size
  · rw [List.drop_eq_getElem_cons (l:=ts.toList) live]
    have h := Rejoin.more (.plain live (untouched skip)) (skipped ts (i:=i+1) live skip)
    simpa [getElem!_pos ts i live] using h
  · have eq : i=ts.size := by omega
    subst i
    simpa using (Rejoin.done : Rejoin ts ts.size [])
termination_by ts.size-i

theorem source (ts : Array Token) : Rejoin ts 0 (rowTemplate ts).toList := by
  unfold rowTemplate
  split
  · obtain ⟨xs,h⟩ := Rejoin.exists_ ts (i:=0) (Nat.zero_le _)
    rw [h.read]
    exact h
  · rename_i empty
    exact skipped ts (Nat.zero_le _) empty

theorem template_iff : rowTemplate ts = result ↔ Rejoin ts 0 result.toList :=
  ⟨fun eq => eq ▸ source ts,fun h => Array.toList_inj.mp ((source ts).unique h)⟩

theorem Rejoin.member (h : Rejoin ts i xs) (mem : t ∈ xs) : ∃ k j, i ≤ k ∧ Entry ts k j t := by
  induction h with
  | done => cases mem
  | more p _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,_,Nat.le_refl _,p⟩
    · obtain ⟨k,j,rel,e⟩ := ih later
      exact ⟨k,j,Nat.le_trans (Nat.le_of_lt p.bounds.1) rel,e⟩

def letters (xs : List Token) := xs.flatMap (·.text.toList)

theorem Rejoin.spelled (h : Rejoin ts i xs) : letters xs = (spelling ts i ts.size).toList := by
  induction h with
  | done => simp [letters,spelling]
  | more e _ ih =>
    have bounds := e.bounds
    rw [spelling_join (Nat.le_of_lt bounds.1) bounds.2]
    simp only [letters,List.flatMap_cons] at *
    rw [ih,e.origin]
    rfl

theorem preserved (ts : Array Token) : letters (rowTemplate ts).toList = letters ts.toList := by
  simpa [spelling,letters] using (source ts).spelled

end ViveProofs.Parser.Layout.Template
