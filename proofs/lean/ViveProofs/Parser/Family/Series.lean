-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header
import ViveProofs.Parser.Cursor

/-! Nonempty lists in the family header. Each item is followed by
    a separator decision in the cursor returned by that item. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Pass.Recursion (loop)
open scoped Pass.Recursion

abbrev Reading (α : Type) := Cursor → α → Cursor → Prop

inductive Series (read : Reading α) (separator : Reading Bool) : Reading (List α)
  | last (item : read s x u) (stop : separator u false t) : Series read separator s [x] t
  | next (item : read s x u) (more : separator u true v) (rest : Series read separator v ys t) :
      Series read separator s (x::ys) t

theorem Series.nonempty (h : Series r sep s xs t) : xs ≠ [] := by cases h <;> simp

def iteration (read : Parse α) (more : Parse Bool) (out : Array α) : Parse (ForInStep (Array α)) := do
  let x ← read
  if ← more then return .yield (out.push x) else return .done (out.push x)

private theorem last : Reads (iteration item more out) s (.done z) t ↔
    ∃ a u, Reads item s a u ∧ Reads more u false t ∧ out.push a = z := by
  simp [iteration,reads_ite,and_assoc,exists_and_left]

theorem iteration_more : Reads (iteration item more out) s (.yield z) t ↔
    ∃ a u, Reads item s a u ∧ Reads more u true t ∧ out.push a = z := by
  simp [iteration,reads_ite,and_assoc,exists_and_left]

private theorem recorded (h : Steps (fun acc => Reads (iteration item more acc)) acc s out t) :
    ∃ xs, Series (Reads item) (Reads more) s xs t ∧ out.toList = acc.toList ++ xs := by
  induction h with
  | done stop =>
    obtain ⟨a,u,one,finished,rfl⟩ := last.mp stop
    exact ⟨[a],.last one finished,by simp⟩
  | more hit _ ih =>
    obtain ⟨a,u,one,go,rfl⟩ := iteration_more.mp hit
    obtain ⟨xs,tail,eq⟩ := ih
    exact ⟨_,.next one go tail,by simpa using eq⟩

private theorem read_back (h : Series (Reads item) (Reads more) s xs t) (eq : out.toList = acc.toList ++ xs) :
    Steps (fun a => Reads (iteration item more a)) acc s out t := by
  induction h generalizing acc with
  | last one stop =>
    refine .done (last.mpr ⟨_,_,one,stop,?_⟩)
    apply Array.toList_inj.mp
    simpa using eq.symm
  | @next _ x _ _ _ _ one go _ ih =>
    have rest := ih (acc:=acc.push x) (by simpa using eq)
    exact .more (iteration_more.mpr ⟨_,_,one,go,rfl⟩) rest

theorem series_loop (item : Parse α) (more) : Frame.Family.series item more = loop (iteration item more) #[] := by
  unfold Frame.Family.series iteration
  simp only [pure_bind,bind_pure]
  rfl

theorem series_iff {item : Parse α} {more : Parse Bool} :
    Reads (Frame.Family.series item more) s xs t ↔ Series (Reads item) (Reads more) s xs.toList t := by
  rw [series_loop,loop_iff]
  constructor
  · intro h
    obtain ⟨ls,trace,eq⟩ := recorded h
    rw [eq]
    exact trace
  · intro h; exact read_back h rfl

theorem series_as {item : Parse α} {more : Parse Bool} {entry : Reading α} {sep : Reading Bool}
    (one : ∀ {s x t}, Reads item s x t ↔ entry s x t) (after : ∀ {s x t}, Reads more s x t ↔ sep s x t) :
    Reads (Frame.Family.series item more) s xs t ↔ Series entry sep s xs.toList t := by
  rw [series_iff]
  have e : Reads item = entry := by funext s x t; exact propext one
  have f : Reads more = sep := by funext s x t; exact propext after
  rw [e,f]

theorem Series.span (h : Series r sep s xs t)
    (item : ∀ {s x t}, r s x t → Span s t ∧ s.pos < t.pos)
    (after : ∀ {s b t}, sep s b t → Span s t) : Span s t ∧ s.pos < t.pos := by
  induction h with
  | last one end_ =>
    obtain ⟨span,inc⟩ := item one
    have stop := after end_
    exact ⟨span.trans stop,Nat.lt_of_lt_of_le inc stop.2⟩
  | next one more _ ih =>
    obtain ⟨span,inc⟩ := item one
    have tail := (after more).trans ih.1
    exact ⟨span.trans tail,Nat.lt_of_lt_of_le inc tail.2⟩

theorem Series.every (h : Series r sep s xs t) (present : x ∈ xs) : ∃ a b, r a x b := by
  induction h with
  | last one _ =>
    cases List.mem_singleton.mp present
    exact ⟨_,_,one⟩
  | next one _ _ ih =>
    rcases List.mem_cons.mp present with rfl | other
    · exact ⟨_,_,one⟩
    · exact ih other

end ViveProofs.Parser.Family
