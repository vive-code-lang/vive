-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Calls.Transform
import ViveProofs.Parser.Layout.Static.Sites

/-! Every source token, including its constructor metadata and site,
    survives call normalization in order. The additional punctuation
    uses sites already present in the input. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical (placeCalls)
open Vive.Surface.Frame.Logical.Calls

def marks := ["(",")",","]

def Generated (ts : Array Token) (t : Token) :=
  ∃ i : Nat, i < ts.size ∧ ∃ w ∈ marks, t = ts[i]!.toSite.delimiter w

inductive Insertion (ts : Array Token) : List Token → List Token → Prop
  | same : Insertion ts xs xs
  | mark (added : Generated ts t) : Insertion ts [] [t]
  | join (a : Insertion ts xs ys) (b : Insertion ts us vs) : Insertion ts (xs++us) (ys++vs)

theorem Insertion.sublist (h : Insertion ts input output) : input.Sublist output := by
  induction h with
  | same => exact List.Sublist.refl _
  | mark => simp
  | join _ _ left right => exact left.append right

theorem Insertion.member (h : Insertion ts input output) (present : t ∈ output) : t ∈ input ∨ Generated ts t := by
  induction h with
  | same => exact .inl present
  | mark added => exact .inr ((List.mem_singleton.mp present).symm ▸ added)
  | join _ _ lhs rhs =>
    rcases List.mem_append.mp present with h | h
    · rcases lhs h with a | b
      · exact .inl (List.mem_append_left _ a)
      · exact .inr b
    · rcases rhs h with a | b
      · exact .inl (List.mem_append_right _ a)
      · exact .inr b

/-- Removing implicit delimiters retains even the authored punctuation. -/
def unmarked (ts : List Token) := ts.filter fun t => !t.isDelimiter

theorem Insertion.unmarked_eq (h : Insertion ts input output) : unmarked input = unmarked output := by
  induction h with
  | same => rfl
  | mark added =>
    obtain ⟨_,_,_,_,rfl⟩ := added
    simp [unmarked,Site.delimiter,Token.isDelimiter]
  | join _ _ lhs rhs =>
    unfold unmarked at *
    rw [List.filter_append,List.filter_append,lhs,rhs]

private theorem add_comma (fit : i < ts.size) : Insertion ts (slice ts i j) (segment ts comma i j) := by
  cases comma
  · exact .same
  · have add : Generated ts (ts[i]!.toSite.delimiter ",") := ⟨i,fit,",",by simp [marks],rfl⟩
    exact (Insertion.mark add).join .same

theorem Args.inserted {stop : Nat} (args : Args ts limit call comma i stop xs) (fit : limit ≤ ts.size) :
    Insertion ts (slice ts i stop) xs := by
  induction args with
  | last | boundary => simpa [slice] using (Insertion.same : Insertion ts [] [])
  | @more i j stop xs comma lt _ _ run tail ih =>
    have next := run.start
    rw [←slice_join (show i ≤ j by omega) tail.bounds.1]
    exact (add_comma (by omega)).join ih

private theorem enclosed (h : Listed ts i j ins) (fit : j ≤ ts.size) :
    Insertion ts (slice ts ins.first ins.stop) (delimit ts ins) := by
  obtain ⟨first,nonempty,last⟩ := h.bounds
  have args := h.args.inserted (Nat.le_trans h.first.bounds.2.2 fit)
  have intro_ : Generated ts (ts[ins.first]!.toSite.delimiter "(") := ⟨_,by omega,"(",by simp [marks],rfl⟩
  have close : Generated ts (ts[ins.stop-1]!.toSite.delimiter ")") := ⟨_,by omega,")",by simp [marks],rfl⟩
  by_cases kind : ins.call
  · simpa [delimit,kind] using (Insertion.mark intro_).join (args.join (.mark close))
  · simpa [delimit,kind] using args

theorem Step.inserted (step : Step ts i j edit) (fit : j ≤ ts.size) :
    Insertion ts (slice ts i j) (printed ts i j edit) := by
  cases edit with
  | none => exact .same
  | some ins =>
    have valid := step.valid
    obtain ⟨first,mid,last⟩ := valid.bounds
    rw [←slice_join (Nat.le_trans first (Nat.le_of_lt mid)) last,←slice_join first (Nat.le_of_lt mid)]
    exact (Insertion.same.join (enclosed valid fit)).join .same

theorem Expansion.inserted (x : Expansion ts i result) : Insertion ts (slice ts i ts.size) result := by
  induction x with
  | done => exact .same
  | row live step _ ih =>
    obtain ⟨start,stop⟩ := step.bounds live
    rw [←slice_join (Nat.le_of_lt start) stop]
    exact (step.inserted stop).join ih

theorem preservation (ts : Array Token) : Insertion ts ts.toList (placeCalls ts).toList := by
  simpa [slice] using (transformed ts).inserted

private theorem final_slice {ts : Array Token} (inside : i < ts.size) (acc : Array Token) :
    (acc ++ ts.extract i ts.size).back? = ts.back? := by
  rw [Array.back?_append]
  have idx : (ts.extract i ts.size).back? = ts.back? := by
    have at_ : i + (ts.size-i-1) = ts.size-1 := by omega
    have live : ts.size-i-1 < ts.size-i := by omega
    have tail : ts.size-1 < ts.size := by omega
    simp [Array.back?,Array.getElem?_extract,at_,live,tail]
  rw [idx]
  have pos : ts.size-1 < ts.size := by omega
  simp [Array.back?,pos]

private theorem before_end (s : Step ts i j (some ins)) (lt : i+1<ts.size) : ins.stop < ts.size := by
  cases s with
  | call _ run valid => have := run.bound; have := valid.bounds.2.2; omega

private theorem ends (x : Expansion ts i result) (live : copied = 0 ∨ copied < ts.size) :
    (walk ts i copied out).back? = ts.back? := by
  induction x generalizing copied out with
  | done end_ =>
    rw [walk,if_neg (by omega)]
    by_cases zero : copied = 0
    · simp [zero]
    · simp only [beq_iff_eq,zero,↓reduceIte]
      exact final_slice (live.resolve_left zero) out
  | @row i j edit _ at_ step _ ih =>
    rw [step.advance at_]
    cases edit with
    | none => exact ih live
    | some ins => exact ih (.inr (before_end step at_))

theorem terminal (ts : Array Token) : (placeCalls ts).back? = ts.back? :=
  ends (transformed ts) (.inl rfl)

theorem locations (ts : Array Token) : Static.Traced ts.toList (placeCalls ts).toList := by
  intro t mem
  rcases (preservation ts).member mem with existing | ⟨i,live,w,_,rfl⟩
  · exact ⟨t,existing,.refl⟩
  · have hit : ts[i]! ∈ ts.toList := by
      rw [Array.mem_toList_iff,getElem!_pos ts i live]
      exact Array.getElem_mem live
    exact ⟨_,hit,rfl,rfl,Nat.le_refl _,.inr rfl⟩

end ViveProofs.Parser.Layout.Calls
