-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Continuation
import ViveProofs.CoreSyntax.Delimiter

/-! Expansion of a final standalone question mark. A common ordinary
    refusal target is either the first existing refusal return or one
    added after the original body, located at its first request. -/
namespace ViveProofs.CoreSyntax.Refusal
open Vive.Core
open Check (expandRefusals refusalLabel refusalRequest)

def Operator (words : List String) := words.headD "" ∉ ["return","fault","jump","branch"]

abbrev before := operandWord

def Ending : Vive.Source.Instruction → Prop
  | .text ws => ∃ args, Cut before ws args ["?"]
  | .invoke c => c.edge = .propagate
  | .supplied c => c.suffix = ["?"]

def Request (ln : Line) := Operator ln.words ∧ Ending ln.content

theorem Request.suffix (h : Request ln) : ∃ args, ln.words = args ++ ["?"] := by
  have end_ := h.2
  unfold Line.words
  generalize ln.content = c at end_ ⊢
  cases c with
  | text ws => obtain ⟨args,cut⟩ := end_; exact ⟨args,cut.source⟩
  | invoke c =>
    change c.edge = .propagate at end_
    refine ⟨"call" :: c.target :: c.binding.words,?_⟩
    simp [Vive.Source.Instruction.words,end_,Check.Continuation.words]
  | supplied c =>
    change c.suffix = ["?"] at end_
    refine ⟨(c.label.map (· ++ ":")).toList ++ c.mode.word :: c.target :: c.args,?_⟩
    simp [Vive.Source.Instruction.words,Vive.Source.SuppliedCall.words,end_]

theorem Request.last (h : Request ln) : ln.words.getLast? = some "?" := List.getLast?_eq_some_iff.mpr h.suffix

def Requested (d : Proc) := ∃ ln ∈ d.body, Request ln

def FirstRequest (d : Proc) (ln : Line) := Request ln ∧ ∃ i, ∃ hi : i < d.body.size,
  d.body[i] = ln ∧ ∀ j (earlier : j < i), ¬Request d.body[j]

def FirstReturn (d : Proc) (pc : Nat) := ∃ fit : pc < d.body.size, d.body[pc].words = ["return","err"] ∧
  ∀ i (earlier : i < pc), d.body[i].words ≠ ["return","err"]

def Missing (d : Proc) := ∀ ln ∈ d.body, ln.words ≠ ["return","err"]

private def returns (ln : Line) := (ln.content matches .text ["return","err"])

private theorem text_iff : List.dropWhile before ws = ["?"] ↔ ∃ args, Cut before ws args ["?"] := by
  simp [←cut_iff,span_eq]

private theorem suffix_control (s : String) (c : Char) (tail : c = ':' ∨ c = ']') :
    (s ++ String.singleton c) ∉ ["return","fault","jump","branch"] := by
  intro bad
  have hit := List.mem_map_of_mem (f := fun x : String => x.toList.getLast?) bad
  rcases tail with rfl | rfl <;> simp [String.toList, String.data_append] at hit
private theorem supplied_operator (call : Vive.Source.SuppliedCall) : Operator call.words := by
  unfold Operator Vive.Source.SuppliedCall.words
  cases lbl : call.label with
  | some n =>
    exact suffix_control n ':' (.inl rfl)
  | none =>
    change call.mode.word ∉ ["return","fault","jump","branch"]
    cases mode : call.mode <;> simp only [Vive.Source.CallMode.word]
    case ordinary | isolated | tail => decide
    case permit b => exact suffix_control _ ']' (.inr rfl)

theorem asks_iff : refusalRequest ln ↔ Request ln := by
  unfold refusalRequest Request Line.words
  cases h : ln.content with
  | invoke c =>
    simp only [Vive.Source.Instruction.words,Operator,Ending]
    cases c.edge <;> simp
  | supplied c => simp [Vive.Source.Instruction.words,Ending,supplied_operator]
  | text ws =>
    simp only [Vive.Source.Instruction.words,Operator,Ending]
    have good : (ws.dropWhile Vive.Source.Call.argument == ["?"]) = true ↔ ∃ args, Cut before ws args ["?"] := by
      rw [beq_iff_eq]; exact text_iff
    cases ws with
    | nil => simp_all
    | cons w rest => split <;> simp_all

private theorem absence : d.body.find? refusalRequest = none ↔ ¬Requested d := by
  simp [Array.find?_eq_none,Requested,← asks_iff]

private theorem first_request : d.body.find? refusalRequest = some ln ↔ FirstRequest d ln := by
  simp only [Array.find?_eq_some_iff_getElem,FirstRequest,← asks_iff, Bool.not_eq_true',Bool.eq_false_iff]

private theorem returns_iff (ln : Line) : returns ln ↔ ln.words = ["return","err"] := by
  unfold returns Line.words
  cases h : ln.content with
  | text ws =>
    simp only [Vive.Source.Instruction.words]
    split <;> simp_all
  | invoke c => simp [Vive.Source.Instruction.words]
  | supplied c =>
    have head := supplied_operator c
    simp [Vive.Source.Instruction.words]
    intro eq
    rw [eq] at head
    simp [Operator] at head

private theorem first_return : d.body.findIdx? returns = some pc ↔ FirstReturn d pc := by
  simp [Array.findIdx?_eq_some_iff_getElem,FirstReturn,returns_iff]

private theorem no_return : d.body.findIdx? returns = none ↔ Missing d := by
  simp [Array.findIdx?_eq_none_iff,Missing,← Bool.not_eq_true,returns_iff]

def rewrite (ln : Line) :=
  if refusalRequest ln then {ln with content := Check.refusalEdge ln.content} else ln

theorem rewrite_same (h : ¬Request ln) : rewrite ln = ln := by
  rw [rewrite,if_neg (mt asks_iff.mp h)]

/-- Every field outside the instruction, including each private grant,
    survives the refusal rewrite. -/
theorem rewrite_line (asked : Request ln) :
    rewrite ln = {ln with content := Check.refusalEdge ln.content} := by
  rw [rewrite,if_pos (asks_iff.mpr asked)]

theorem rewrite_call (asked : Request ln) (call : ln.content = .invoke c) :
    rewrite ln = {ln with content := .invoke {c with edge := .otherwise refusalLabel}} := by
  rw [rewrite_line asked,call]
  rfl

theorem rewrite_flat (asked : Request ln) (req : ln.words = args ++ ["?"])
    (flat : ∀ c, ln.content ≠ .invoke c) :
    rewrite ln = {ln with content := args ++ ["else",refusalLabel]} := by
  rw [rewrite_line asked]
  cases h : ln.content with
  | invoke c => exact (flat c h).elim
  | text _ | supplied _ =>
    simp only [Check.refusalEdge]
    unfold Line.words at req
    rw [h] at req
    rw [req]
    simp

theorem rewrite_words (asked : Request ln) (req : ln.words = args ++ ["?"]) :
    (rewrite ln).words = args ++ ["else",refusalLabel] := by
  by_cases typed : ∃ c, ln.content = .invoke c
  · obtain ⟨c,call⟩ := typed
    have edge : c.edge = .propagate := by simpa [call,Ending] using asked.2
    simp only [Line.words,call,Vive.Source.Instruction.words,edge,Check.Continuation.words] at req
    change ("call" :: c.target :: c.binding.words) ++ ["?"] = args ++ ["?"] at req
    rw [rewrite_call asked call,← List.append_cancel_right req]
    rfl
  · rw [rewrite_flat asked req (by simpa using typed)]
    rfl

theorem rewrite_asked (asked : Request ln) :
    (rewrite ln).words = ln.words.dropLast ++ ["else",refusalLabel] := by
  obtain ⟨args,eq⟩ := asked.suffix
  rw [rewrite_words asked eq,eq]
  simp

def errorLine (first : Line) : Line := {location := first.location,content := ["return","err"]}

inductive Expanded (d : Proc) : Proc → Prop where
  | idle (no : ¬ Requested d) : Expanded d d
  | reused (need : Requested d) (existing : FirstReturn d pc) :
      Expanded d {d with body := d.body.map rewrite, labels := (refusalLabel,pc) :: d.labels}
  | appended (first : FirstRequest d ln) (missing : Missing d) :
      Expanded d {d with body := (d.body.map rewrite).push (errorLine ln), labels := (refusalLabel,d.body.size) :: d.labels}

private theorem expand (d : Proc) : expandRefusals d =
    match d.body.find? refusalRequest with
    | none => d
    | some ln =>
      let target := d.body.findIdx? returns
      let body := d.body.map rewrite
      {d with labels := (refusalLabel,target.getD d.body.size) :: d.labels
              body := if target.isSome then body else body.push (errorLine ln)} := by
  simp only [expandRefusals, Id.run, Id.pure_eq]
  cases d.body.find? refusalRequest <;> rfl

theorem expanded (d : Proc) : Expanded d (expandRefusals d) := by
  rw [expand]
  cases req : d.body.find? refusalRequest with
  | none => exact .idle (absence.mp req)
  | some ln =>
    cases target : d.body.findIdx? returns with
    | none => exact .appended (first_request.mp req) (no_return.mp target)
    | some pc =>
      have need : Requested d := by
        obtain ⟨mark,i,bound,eq,_⟩ := first_request.mp req
        exact ⟨ln,Array.mem_iff_getElem.mpr ⟨i,bound,eq⟩,mark⟩
      exact .reused need (first_return.mp target)

theorem expand_iff : expandRefusals d = out ↔ Expanded d out := by
  constructor
  · rintro rfl
    exact expanded d
  · intro h
    rw [expand]
    cases h with
    | idle no => rw [absence.mpr no]
    | reused need existing =>
      rw [first_return.mpr existing]
      cases req : d.body.find? refusalRequest with
      | none => exact (absence.mp req need).elim
      | some ln => rfl
    | appended first missing => rw [first_request.mpr first,no_return.mpr missing]; rfl

end ViveProofs.CoreSyntax.Refusal
