-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Rows

/-! A row spans the tokens up to its first physical line break
    outside parentheses or the end marker. A qualified-code lookahead
    recognizes an adjacent colon pair or a compound colon spelling. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical.Rows (scan depthAfter stop)

/-- The depth at a token counts the active opening parentheses. At a
    physical line break, a positive depth extends this row and a zero
    depth starts the next. -/
inductive Span (ts : Array Token) (within : Nat → Bool) : (row depth start stop : Nat) → Prop where
  | final (last : ¬ (i < ts.size ∧ within i)) : Span ts within line d i i
  | next (live : i < ts.size ∧ within i) (diff : ts[i]!.line ≠ line) : Span ts within line 0 i i
  | token (live : i < ts.size ∧ within i) (read : ts[i]!.line = line ∨ d ≠ 0)
      (more : Span ts within ts[i]!.line (depthAfter ts[i]!.text d) (i+1) j) : Span ts within line d i j

theorem Span.forward (x : Span ts within row d i j) : i ≤ j := by induction x <;> omega
theorem Span.each (x : Span ts within row d i j) (lo : i ≤ k) (hi : k < j) : k < ts.size ∧ within k := by
  induction x with
  | final | next => omega
  | @token start _ _ _ live _ _ ih =>
    by_cases same : start = k
    · simpa [same] using live
    · exact ih (by omega) hi

theorem Span.bound (x : Span ts within row d i j) (active : i ≤ ts.size) : j ≤ ts.size := by
  induction x <;> omega

theorem Span.unique (x : Span ts within row d start a) (y : Span ts within row d start b) : a = b := by
  induction x generalizing b with
  | final eq => cases y <;> simp_all
  | next live diff => cases y <;> simp_all
  | token live read more ih =>
    cases y with
    | final eq => contradiction
    | next _ diff => simp_all
    | token _ _ other => exact ih other

theorem Span.progress (x : Span ts within ts[start]!.line d start last)
    (live : start < ts.size ∧ within start) : start < last := by
  cases x with
  | final h => contradiction
  | next _ h => contradiction
  | token _ _ more => exact more.forward

/-- The scanner never splits neighboring tokens on one physical line. -/
theorem Span.follows (x : Span ts within row d i j) (lo : i ≤ k) (hi : k < j)
    (next : k+1 < ts.size ∧ within (k+1)) (same : ts[k+1]!.line = ts[k]!.line) : k+1 < j := by
  induction x with
  | final | next => omega
  | @token i _ _ _ _ _ more ih =>
    by_cases here : k = i
    · subst k
      rw [←same] at more
      exact more.progress next
    · exact ih (by omega) hi

def qualifier (ts : Array Token) (i : Nat) :=
  let word := ts[i]!.text
  if word == ":" then ts[i+1]!.text == ":" else word.contains ':'

def Qualified (ts : Array Token) (lo hi : Nat) := ∃ i, lo ≤ i ∧ i < hi ∧ qualifier ts i

private theorem unmarked : ¬Qualified ts i i := by rintro ⟨_,_,_,_⟩; omega

private theorem start (ok : i+1 ≤ j) : Qualified ts i j ↔ qualifier ts i ∨ Qualified ts (i+1) j := by
  constructor
  · rintro ⟨n,lo,hi,q⟩
    by_cases eq : n = i
    · exact .inl (eq ▸ q)
    · exact .inr ⟨n,by omega,hi,q⟩
  · rintro (q | ⟨n,lo,hi,q⟩)
    · exact ⟨i,Nat.le_refl _,ok,q⟩
    · exact ⟨n,by omega,hi,q⟩

private theorem scan_row (h : scan ts line enabled i prev within d = (last,hit)) :
    Span ts within line d i last ∧ (hit = true ↔ prev = true ∨ enabled = true ∧ Qualified ts i last) := by
  rw [scan] at h
  split at h
  · rename_i live
    have initial := live.1
    have next := live
    dsimp only at h
    split at h
    · rename_i same
      obtain ⟨rest,flag⟩ := scan_row h
      have here : ts[i]!.line = line ∨ d ≠ 0 := by simpa [getElem!_pos ts i initial] using same
      have span : Span ts within ts[i]!.line (depthAfter ts[i]!.text d) (i+1) last := by
        simpa only [getElem!_pos ts i initial] using rest
      refine ⟨.token next here span,?_⟩
      rw [start rest.forward]
      unfold qualifier
      simp only [getElem!_pos ts i initial]
      cases prev <;> cases enabled <;> simp_all
    · rename_i different
      cases h
      have ne : ts[i]!.line ≠ line ∧ d = 0 := by simpa [getElem!_pos ts i initial] using different
      rw [ne.2]
      exact ⟨.next next ne.1,by simp [unmarked]⟩
  · rename_i done
    cases h
    exact ⟨.final done,by simp [unmarked]⟩
termination_by ts.size-i

theorem scanSpan : scan ts line enabled i prev within = (last,hit) ↔
    Span ts within line 0 i last ∧ (hit = true ↔ prev = true ∨ enabled = true ∧ Qualified ts i last) := by
  constructor
  · exact scan_row
  · rintro ⟨extent,flag⟩
    cases h : scan ts line enabled i prev within with
    | mk last' hit' =>
      obtain ⟨first,mark⟩ := scan_row h
      have eq := first.unique extent
      subst last'
      have same := mark.trans flag.symm
      cases hit <;> cases hit' <;> simp_all

theorem scannedSpan (ts : Array Token) (line within i) : Span ts within line 0 i (scan ts line false i false within).1 :=
  (scanSpan.mp (show scan ts line false i false within = (_,_) from rfl)).1

theorem stop_bound (h : i ≤ ts.size) : stop ts i ts.size ≤ ts.size := by
  have := (scannedSpan ts ts[i]!.line (fun k => k < ts.size) i).bound h
  simpa [stop] using this

def Extent (ts : Array Token) (row i j : Nat) :=
  i < ts.size ∧ Span ts (fun k => k < ts.size-1) row 0 i j

theorem Extent.forward (s : Extent ts row i j) : i ≤ j := s.2.forward
theorem Extent.bound (s : Extent ts row i j) : j < ts.size := by
  have := s.1
  by_cases eq : j ≤ i
  · omega
  · obtain ⟨_,bound⟩ := s.2.each (k:=j-1) (by omega) (by omega)
    simp only [decide_eq_true_eq] at bound
    omega
theorem Extent.unique (s : Extent ts row i j) (t : Extent ts row i k) : j = k := s.2.unique t.2
theorem Extent.progress (s : Extent ts ts[i]!.line i j) (live : i+1 < ts.size) : i < j :=
  s.2.progress ⟨by omega,by simp; omega⟩

theorem Extent.follows (s : Extent ts row i j) (lo : i ≤ k) (hi : k < j)
    (next : k+2 < ts.size) (same : ts[k+1]!.line = ts[k]!.line) : k+1 < j :=
  s.2.follows lo hi ⟨by omega,by simp; omega⟩ same

theorem scan_iff (initial : i < ts.size) : scan ts line enabled i prev = (last,hit) ↔
    Extent ts line i last ∧ (hit = true ↔ prev = true ∨ enabled = true ∧ Qualified ts i last) := by
  simpa [Extent,initial] using (scanSpan (ts:=ts) (within:=fun k => k < ts.size-1) (line:=line) (i:=i) (enabled:=enabled)
    (prev:=prev) (last:=last) (hit:=hit))

def Line (ts : Array Token) (start last : Nat) := Extent ts ts[start]!.line start last

theorem complete (initial : i < ts.size) : Line ts i (stop ts i) :=
  ⟨initial,scannedSpan ts ts[i]!.line (fun k => k < ts.size-1) i⟩

end ViveProofs.Parser.Layout
