-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Stream
import ViveProofs.CoreSyntax.Header.Clauses

/-! Searching and processing a file as a sequence of physical rows.
    A reader consuming each row once has the ordinary finite list
    semantics, including the exact position of the first matching row. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source.Rows (Cursor Row Extent seek seekBy foldM visit)
open Header (bind_iff)

def findBy (step : Row → α → Option α) (c : Cursor) (s : α) : List Row → Cursor × Option Row
  | [] => (c,none)
  | r :: rows => match step r s with
    | none => (c,some r)
    | some next => findBy step r.after next rows

theorem Trace.seekBy_eq (trace : Trace text c rows end_) (step : Row → α → Option α) (s : α) :
    seekBy text step c s = findBy step c s rows := by
  induction trace generalizing s with
  | eof end_ => rw [seekBy,dif_neg (Nat.not_lt.mpr end_)]; rfl
  | step inside first _ ih =>
    rw [seekBy,dif_pos inside,first,findBy]; simp only [ih]; rfl

def find (pred : Substring → Bool) (c : Cursor) : List Row → Cursor × Option Row
  | [] => (c,none)
  | r :: rows => if pred r.slice then (c,some r) else find pred r.after rows

theorem Trace.seek_eq (trace : Trace s c rows end_) : seek s pred c = find pred c rows := by
  induction trace with
  | eof end_ => rw [seek,seekBy,dif_neg (Nat.not_lt.mpr end_)]; rfl
  | @step r _ _ _ inside first _ ih =>
    rw [seek,seekBy,dif_pos inside,first,find]
    dsimp only
    cases pred r.slice <;> first | rfl | exact ih

theorem found (rows : List Row) (c : Cursor) : (find pred c rows).2 = rows.find? (pred ·.slice) := by
  induction rows generalizing c with
  | nil => rfl
  | cons r rows ih =>
    cases h : pred r.slice <;> simp [find,h,ih]

theorem Trace.any_eq {pred : Substring → Bool} (trace : Trace text c rows stop) :
    (visit (m := Option) text
      (fun r _ => if pred r.slice then none else some ((),{})) c.byte c.number ()).isNone = (find pred c rows).2.isSome := by
  induction trace with
  | eof h => rw [visit,dif_neg (Nat.not_lt.mpr h)]; rfl
  | @step r _ _ c inside first _ ih =>
    subst r
    rw [visit,dif_pos inside,find]
    dsimp only
    cases pred (c.row text).slice <;> first | rfl | exact ih

theorem Document.any_iff (input : Document text rows last) :
    Vive.Source.Rows.any text pred ↔ ∃ row ∈ rows, pred row.slice := by
  rw [Vive.Source.Rows.any,input.trace.any_eq,found,List.find?_isSome]

theorem extent_eq (lo : start.byte ≤ stop.byte) (hi : start.number ≤ stop.number) :
    (start : Cursor).advance (start.extent stop) = stop := by
  rcases start with ⟨_,_⟩; rcases stop with ⟨_,_⟩
  simp [Cursor.advance,Cursor.extent,Nat.add_sub_of_le lo,Nat.add_sub_of_le hi]

@[simp] theorem no_advance (start : Cursor) : start.advance {} = start := by cases start; rfl

theorem Trace.seek_bound (input : Trace text c rows last) :
    let next := (seek text pred c).1
    c.byte ≤ next.byte ∧ c.number ≤ next.number := by
  rw [input.seek_eq]
  induction input with
  | eof => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | @step r rows stop c inside first _ ih =>
    rw [find]
    split
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · rw [←first] at ih
      have := Vive.Source.Rows.lineEnd_ge text c.byte
      rw [←first]
      simp only [Row.after,Cursor.row] at ih ⊢
      omega

theorem Trace.foldl_eq (trace : Trace text c rows stop) (step : α → Row → α) (acc : α) :
    Vive.Source.Rows.foldl text step c acc = rows.foldl step acc := by
  induction trace generalizing acc with
  | eof h => rw [Vive.Source.Rows.foldl,visit,dif_neg (Nat.not_lt.mpr h)]; rfl
  | @step r _ _ c inside first _ ih =>
    rw [Vive.Source.Rows.foldl,visit,dif_pos inside]
    change Vive.Source.Rows.foldl text step (c.row text).after (step acc (c.row text)) = _
    rw [first,ih,List.foldl_cons]

/-- Interpret rows using a relation describing the transition in the
    declaration parser. Each row consumes its own LF or reaches EOF. -/
inductive Read (step : Row → α → α → Prop) : List Row → α → α → Prop where
  | done : Read step [] a a
  | more (head : step r a b) (rest : Read step rows b z) : Read step (r::rows) a z

theorem Read.cons_iff : Read step (r::rows) a z ↔ ∃ b, step r a b ∧ Read step rows b z := by
  constructor
  · intro h; cases h with | more x xs => exact ⟨_,x,xs⟩
  · rintro ⟨_,x,xs⟩; exact .more x xs

theorem Read.project_iff {f : α → β} {step : Row → α → α → Prop} {next : Row → β → β → Prop}
    (per : ∀ r ∈ rows, ∀ a z, (∃ b, step r a b ∧ f b = z) ↔ next r (f a) z) :
    (∃ b, Read step rows start b ∧ f b = z) ↔ Read next rows (f start) z := by
  induction rows generalizing start with
  | nil =>
    constructor
    · rintro ⟨b,h,rfl⟩; cases h; exact .done
    · intro h; cases h; exact ⟨_,.done,rfl⟩
  | cons r rows ih =>
    have first := List.forall_mem_cons.mp per
    simp only [Read.cons_iff]
    constructor
    · rintro ⟨b,⟨i,a,tail⟩,last⟩
      exact ⟨f i,(first.1 ..).mp ⟨_,a,rfl⟩,(ih first.2).mp ⟨_,tail,last⟩⟩
    · rintro ⟨i,head,tail⟩
      obtain ⟨i',a,rfl⟩ := (first.1 ..).mpr head
      obtain ⟨b,s,last⟩ := (ih first.2).mpr tail
      exact ⟨b,⟨i',a,s⟩,last⟩

theorem Trace.fold_iff (input : Trace text c rows last) {step : Row → α → Except String (α × Extent)}
    (ordinary : ∀ r ∈ rows, ∀ i j skip, step r i = .ok (j,skip) ↔ next r i j ∧ skip = {}) :
    foldM text step c i = .ok j ↔ Read next rows i j := by
  induction input generalizing i with
  | eof h =>
    rw [foldM,visit,dif_neg (Nat.not_lt.mpr h)]
    constructor <;> intro eq <;> cases eq
    · exact .done
    · rfl
  | step inside eq _ ih =>
    rw [foldM,visit,dif_pos inside]
    dsimp only
    rw [eq,bind_iff,Read.cons_iff]
    have rest := List.forall_mem_cons.mp ordinary
    constructor
    · rintro ⟨⟨x,k⟩,run,done⟩
      obtain ⟨h,rfl⟩ := (rest.1 _ _ _).mp run
      simp only [no_advance] at done
      exact ⟨_,h,(ih rest.2).mp done⟩
    · rintro ⟨x,h,done⟩
      refine ⟨(x,{}),(rest.1 _ _ _).mpr ⟨h,rfl⟩,?_⟩
      simp only [no_advance]
      exact (ih rest.2).mpr done

end ViveProofs.CoreSyntax.File
