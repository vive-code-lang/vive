-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Refusal.Expansion
import ViveProofs.CoreSyntax.Body.Extension

/-! The original PCs survive refusal expansion. Every request shares
    one in-bounds return without moving the normal fallthrough boundary. -/
namespace ViveProofs.CoreSyntax.Refusal
open Vive.Core
open Check (refusalLabel)

theorem Expanded.header (h : Expanded d q) : Body.header q = Body.header d := by
  cases h <;> rfl

theorem Expanded.length (h : Expanded d q) : d.body.size ≤ q.body.size ∧ q.body.size ≤ d.body.size+1 := by
  cases h <;> simp

theorem Expanded.original {pc : Nat} (h : Expanded d q) (source : d.body[pc]? = some line) :
    q.body[pc]? = some (rewrite line) := by
  obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp source
  cases h with
  | idle no =>
    have idle : ¬Request line := fun req => no ⟨line,Array.mem_of_getElem? source,req⟩
    rw [rewrite_same idle]
    exact source
  | reused _ _ => simp [source]
  | appended _ _ => simp [Array.getElem?_push,Nat.ne_of_lt inside,source]

/-- The address assignment pass preserves a direct control line verbatim,
    including when its authored operands will fail syntax checking. -/
theorem Expanded.direct {pc : Nat} (h : Expanded d q) (source : d.body[pc]? = some line)
    (control : ¬Operator line.words) : q.body[pc]? = some line := by
  rw [h.original source,rewrite_same (fun req => control req.1)]

theorem Expanded.lookup (h : Expanded d q) (authored : name ≠ refusalLabel) :
    q.labels.lookup name = d.labels.lookup name := by
  cases h with
  | idle => rfl
  | reused | appended => simp [List.lookup,beq_eq_false_iff_ne.mpr authored]

theorem Expanded.bounds (h : Expanded d q) (fits : ∀ addr ∈ d.labels, addr.2 < d.body.size) :
    ∀ addr ∈ q.labels, addr.2 < q.body.size := by
  have grow : ∀ addr ∈ d.labels, addr.2 < q.body.size :=
    fun a ha => Nat.lt_of_lt_of_le (fits a ha) h.length.1
  cases h with
  | idle => exact fits
  | reused _ old =>
    obtain ⟨fit,_⟩ := old
    exact List.forall_mem_cons.mpr ⟨by simpa,grow⟩
  | appended _ _ => exact List.forall_mem_cons.mpr ⟨by simp,grow⟩

private theorem not_request (ret : line.words = ["return","err"]) : ¬Request line := by
  intro req
  have := req.last
  simp [ret] at this

structure Target (d q : Proc) (pc : Nat) : Prop where
  address : q.labels.lookup refusalLabel = some pc
  instruction : ∃ l, q.body[pc]? = some l ∧ l.words = ["return","err"]
  origin : FirstReturn d pc ∨ (pc = d.body.size ∧ Missing d ∧
    ∃ req, FirstRequest d req ∧ q.body[pc]? = some (errorLine req))

theorem Target.inside (h : Target d q pc) : pc < q.body.size := by
  obtain ⟨_,at_,_⟩ := h.instruction
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp at_
  exact bound

theorem Expanded.target (h : Expanded d q) (uses : Requested d) : ∃ pc, Target d q pc := by
  cases h with
  | idle no => contradiction
  | @reused pc _ old =>
    refine ⟨pc,by simp,?_,.inl old⟩
    obtain ⟨fit,err,_⟩ := old
    refine ⟨d.body[pc],?_,err⟩
    simp [Array.getElem?_eq_getElem fit,rewrite_same (not_request err)]
  | @appended first req missing =>
    have inserted : ((d.body.map rewrite).push (errorLine first))[d.body.size]? = some (errorLine first) := by
      rw [Array.getElem?_push,Array.size_map,if_pos rfl]
    exact ⟨d.body.size,by simp,⟨_,inserted,rfl⟩,.inr ⟨rfl,missing,first,req,inserted⟩⟩

private theorem done (ln : Line) : ¬Request (rewrite ln) := by
  by_cases req : Request ln
  · obtain ⟨args,eq⟩ := req.suffix
    rw [rewrite_words req eq]
    intro ask
    have := ask.last
    simp [Line.words,Vive.Source.Instruction.words,refusalLabel] at this
  · rwa [rewrite_same req]

theorem Expanded.closed (h : Expanded d q) : ¬Requested q := by
  have inert : ∀ l ∈ d.body.map rewrite, ¬Request l := by
    intro ln mem
    obtain ⟨l,_,rfl⟩ := Array.mem_map.mp mem
    exact done l
  cases h with
  | idle no => exact no
  | reused _ _ => rintro ⟨ln,mem,req⟩; exact inert ln mem req
  | appended _ _ =>
    rintro ⟨ln,mem,req⟩
    rcases Array.mem_push.mp mem with h | rfl
    · exact inert ln h req
    · exact not_request rfl req

theorem idempotent (d : Proc) : Check.expandRefusals (Check.expandRefusals d) = Check.expandRefusals d :=
  expand_iff.mpr (.idle (expanded d).closed)

end ViveProofs.CoreSyntax.Refusal
