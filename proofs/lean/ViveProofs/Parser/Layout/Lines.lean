-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Rows

/-! A row spans the tokens up to its first physical line break
    outside parentheses or the end marker. Lookahead recognizes
    explicit array types, colon pairs and compound colon spellings. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical.Rows (arrayHead continued scan depthAfter stop)

/-- A preceding token can contain the parentheses that reached this line. -/
def Continued (ts : Array Token) (i : Nat) :=
  ∃ col, ts[i-1]!.continuation? = some (ts[i]!.line,col)

theorem continued_iff : continued ts i ↔ Continued ts i := by
  unfold continued Continued
  cases ts[i-1]!.continuation? with
  | none => simp
  | some p => cases p; simp

theorem breakBefore_iff : Frame.Logical.Rows.breakBefore ts i ↔
    ts[i]!.line ≠ ts[i-1]!.line ∧ ¬Continued ts i := by
  rw [←continued_iff]
  simp [Frame.Logical.Rows.breakBefore]

/-- At a new physical line, an open parenthesis or a folded spelling
    reaching that line extends the row. -/
inductive Span (ts : Array Token) (within : Nat → Bool) : (row depth start stop : Nat) → Prop where
  | final (last : ¬ (i < ts.size ∧ within i)) : Span ts within line d i i
  | next (live : i < ts.size ∧ within i) (diff : ts[i]!.line ≠ line ∧ ¬Continued ts i) : Span ts within line 0 i i
  | token (live : i < ts.size ∧ within i) (read : (ts[i]!.line = line ∨ d ≠ 0) ∨ Continued ts i)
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
  | next _ h => exact (h.1 rfl).elim
  | token _ _ more => exact more.forward

/-- A token’s first and last lines both belong to its logical row. -/
theorem Span.follows (x : Span ts within row d i j) (lo : i ≤ k) (hi : k < j)
    (next : k+1 < ts.size ∧ within (k+1))
    (same : ts[k+1]!.line = ts[k]!.line ∨ Continued ts (k+1)) : k+1 < j := by
  induction x with
  | final | next => omega
  | @token i _ _ _ _ _ more ih =>
    by_cases here : k = i
    · subst k
      generalize depthAfter ts[i]!.text _ = depth at more
      cases more with
      | final h => contradiction
      | next _ h => exact (same.elim h.1 h.2).elim
      | token _ _ tail => exact tail.forward
    · exact ih (by omega) hi

def qualifier (ts : Array Token) (i : Nat) :=
  let word := ts[i]!.text
  word.front == '`' || arrayHead word && ts[i+1]?.any (·.text == "<") || word.contains ':' && !(word matches ":" | ":=")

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
      have here : (ts[i]!.line = line ∨ d ≠ 0) ∨ Continued ts i := by simpa [getElem!_pos ts i initial,continued_iff] using same
      have span : Span ts within ts[i]!.line (depthAfter ts[i]!.text d) (i+1) last := by
        simpa only [getElem!_pos ts i initial] using rest
      refine ⟨.token next here span,?_⟩
      rw [start rest.forward]
      unfold qualifier
      simp only [getElem!_pos ts i initial]
      cases prev <;> cases enabled <;> simp_all <;> rfl
    · rename_i different
      cases h
      have ne : (ts[i]!.line ≠ line ∧ d = 0) ∧ ¬Continued ts i := by simpa [getElem!_pos ts i initial,continued_iff] using different
      rw [ne.1.2]
      exact ⟨.next next ⟨ne.1.1,ne.2⟩,by simp [unmarked]⟩
  · rename_i done
    cases h
    exact ⟨.final done,by simp [unmarked]⟩
termination_by ts.size-i

theorem reaches_iff : Frame.Logical.Rows.reaches ts first last depth ↔
    ts[first]!.line = ts[last]!.line ∨
      ∃ k, last < k ∧ Span ts (fun i => i ≤ last) ts[first]!.line depth first k := by
  unfold Frame.Logical.Rows.reaches
  cases h : scan ts ts[first]!.line false first false (fun i => i ≤ last) depth with
  | mk k hit =>
    have row := (scan_row h).1
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    constructor
    · rintro (same | valid)
      · exact .inl same
      · exact .inr ⟨k,valid,row⟩
    · rintro (same | ⟨j,valid,span⟩)
      · exact .inl same
      · exact .inr (row.unique span ▸ valid)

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
  s.2.follows lo hi ⟨by omega,by simp; omega⟩ (.inl same)

theorem scan_iff (initial : i < ts.size) : scan ts line enabled i prev = (last,hit) ↔
    Extent ts line i last ∧ (hit = true ↔ prev = true ∨ enabled = true ∧ Qualified ts i last) := by
  simpa [Extent,initial] using (scanSpan (ts:=ts) (within:=fun k => k < ts.size-1) (line:=line) (i:=i) (enabled:=enabled)
    (prev:=prev) (last:=last) (hit:=hit))

def Line (ts : Array Token) (start last : Nat) := Extent ts ts[start]!.line start last

theorem complete (initial : i < ts.size) : Line ts i (stop ts i) :=
  ⟨initial,scannedSpan ts ts[i]!.line (fun k => k < ts.size-1) i⟩

end ViveProofs.Parser.Layout
