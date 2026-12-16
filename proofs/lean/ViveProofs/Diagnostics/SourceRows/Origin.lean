-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ControlFlow.Spans

/-! VC-018. Source rows of a body after elaboration of its operands and calls. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

/-- Inserted lines retain the location of their parent. Every emitted
    fault preserves its parent row up to expansion of unwind priorities. -/
structure Follows (source target : Line) : Prop where
  location : target.location = source.location
  fault : target.words = ["fault"] → target = {source with priorities := target.priorities}

structure Generated (loc : String) (line : Line) : Prop where
  location : line.location = loc
  ordinary : line.words ≠ ["fault"]

theorem Follows.refl (line : Line) : Follows line line := ⟨rfl,fun _ => rfl⟩

theorem Follows.new (g : Generated line.location output) : Follows line output :=
  ⟨g.location,fun h => (g.ordinary h).elim⟩

theorem Follows.trans (a : Follows x y) (b : Follows y z) : Follows x z := by
  refine ⟨b.location.trans a.location,fun fault => ?_⟩
  have h := b.fault fault
  have same := congrArg Line.words h
  exact h.trans (congrArg (fun row : Line => {row with priorities := z.priorities}) (a.fault (same.symm.trans fault)))

inductive Source (d : Proc) : Line → Prop
  | header (made : Generated d.location line) : Source d line
  | body (pc : Nat) (at_ : d.body[pc]? = some line) (from_ : Follows line target) : Source d target

theorem Source.fault (s : Source d line) (fault : line.words = ["fault"]) :
    ∃ (pc : Nat) (original : Line), d.body[pc]? = some original ∧ line = {original with priorities := line.priorities} := by
  cases s with
  | header g => exact (g.ordinary fault).elim
  | body pc at_ from_ => exact ⟨pc,_,at_,from_.fault fault⟩

theorem Source.original (member : line ∈ d.body) : Source d line := by
  obtain ⟨i,h⟩ := Array.mem_iff_getElem?.mp member
  exact .body i h (.refl line)

theorem Source.follows (s : Source d line) (from_ : Follows line next) : Source d next := by
  cases s with
  | header g =>
    refine .header ⟨from_.location.trans g.location,fun h => g.ordinary ?_⟩
    exact (congrArg Line.words (from_.fault h)).symm.trans h
  | body pc at_ prior => exact .body pc at_ (prior.trans from_)

theorem Source.new (s : Source d line) (made : Generated line.location next) : Source d next :=
  s.follows (.new made)

def All (P : Line → Prop) (lines : Array Line) := ∀ x ∈ lines, P x

@[simp] theorem All.empty : All P #[] := by simp [All]

@[simp] theorem All.push : All P (lines.push x) ↔ All P lines ∧ P x := by
  simp [All,Array.mem_push,or_imp,forall_and]

@[simp] theorem All.append : All P (a ++ b) ↔ All P a ∧ All P b := by
  simp [All,Array.mem_append,or_imp,forall_and]

structure Carries (source target : Proc) : Prop where
  location : target.location = source.location
  rows : All (Source source) target.body

theorem Carries.refl (d : Proc) : Carries d d := ⟨rfl,fun _ m => Source.original m⟩

theorem Carries.trace (c : Carries s d) (origin : Source d line) : Source s line := by
  cases origin with
  | header made => exact .header (c.location ▸ made)
  | body pc at_ from_ => exact (c.rows _ (Array.mem_of_getElem? at_)).follows from_

theorem Carries.trans (a : Carries x y) (b : Carries y z) : Carries x z :=
  ⟨b.location.trans a.location,fun l m => a.trace (b.rows l m)⟩

open ControlFlow in
theorem loop' {xs : List α} {step : (x : α) → x ∈ xs → β → Result (ForInStep β)} (P : β → Prop)
    (run : forIn' xs init step = .ok out) (start : P init)
    (each : ∀ x h v, P v → Result.Ensures (Yields P) (step x h v)) : P out := by
  induction xs generalizing init with
  | nil => cases Except.ok.inj run; exact start
  | cons x xs ih =>
    rw [List.forIn'_cons] at run
    obtain ⟨head,hit,tail⟩ := Result.bind_ok run
    have rule := each x (by simp) init start
    unfold Result.Ensures at rule
    have next := rule head hit
    cases head with
    | done => contradiction
    | yield y => exact ih tail next (fun a h => each a (List.mem_cons_of_mem _ h))

open ControlFlow in
theorem loop {xs : List α} {step : α → β → Result (ForInStep β)} (P : β → Prop)
    (run : forIn xs init step = .ok out) (start : P init)
    (each : ∀ x ∈ xs, ∀ v, P v → Result.Ensures (Yields P) (step x v)) : P out :=
  loop' (step := fun x _ v => step x v) P run start each

/-- Fault has a unique token encoding, even for rows created
    programmatically with a structured invocation as their content. -/
theorem exact_fault {line : Line} (eq : line.words = ["fault"]) : line.content = .text ["fault"] := by
  unfold Line.words at eq
  cases h : line.content <;> simp [h,Vive.Source.Instruction.words] at eq
  · rw [eq]
  · rename_i c
    cases mark : c.label <;> simp [Vive.Source.SuppliedCall.words,mark] at eq

theorem Follows.edit (site : Line) (words : List String) (same : words = ["fault"] → site.words = ["fault"]) :
    Follows site {site with content := .text words} := by
  refine ⟨rfl,fun eq => ?_⟩
  change words = ["fault"] at eq
  rw [eq,←exact_fault (same eq)]

theorem fold {xs : List α} {step : β → α → Result β} (P : Nat → β → Prop)
    (run : xs.foldlM step init = .ok out) (start : P i init)
    (each : ∀ j a x b, P j a → step a x = .ok b → P (j+1) b) : P (i+xs.length) out := by
  induction xs generalizing i init with
  | nil => cases Except.ok.inj run; exact start
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨b,ok,done⟩ := Result.bind_ok run
    rw [List.length_cons, show i + (xs.length+1) = (i+1) + xs.length by omega]
    exact ih done (each i init x b start ok)

end ViveProofs.Diagnostics.SourceRows
