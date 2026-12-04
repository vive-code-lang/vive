-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Calls
import ViveProofs.Typing.Producer.Protocol
import ViveProofs.Typing.Producer.CallArity
import ViveProofs.Typing.Producer.SharedInputs
import ViveProofs.Typing.Producer.PermissionProjection
import ViveProofs.Typing.Producer.Headers
import ViveProofs.Typing.Producer.Source
import ViveProofs.Typing.Producer.Selected
import ViveProofs.Typing.Declarations
import ViveProofs.Typing.Report
import ViveProofs.Typing.Vacancies

/-!
# Path-sensitive typing of allocated Core

An annotation describes a join of the incoming frames at an instruction.
Here a path carries its own frame and vacancy fact through each instruction
before any join. It follows the outcome rules of the allocated graph, given
only a call-preservation plan. A call uses the callee's two exit contracts. A
refused window preflight keeps the caller's incoming frame. Each body is
checked from its own entry, including bodies used recursively.

The path theorem relates these individual frames to the actual occupancy
and unwind masks in the graph, including at loop backedges. Paths concern
static transfer of slot states. They abstract from the values and provider
replies which select an outcome in Reference.
-/

namespace ViveProofs.Typing

open Vive.Core Vive.Core.Typing

/-- Finite paths from the declared input frame, carrying their own successor
    states through joins. The relation is independent of inferred annotations. -/
inductive Path (g : Env) (code : Array Instr) : Nat → Point → Prop
  | enter : Path g code 0 ⟨entry g, none⟩
  | next : Path g code pc s → code[pc]? = some ins → Next g pc s ins k t →
      Path g code k t

private theorem returned_refusal (chosen : p.methods.select ⟨name, types⟩ = .ok target)
    (hit : p.findProc? target.name = some callee) (impl : body callee)
    {k : Nat} (returned : callee.code[k]? = some (.ret false)) :
    refuses (env p d plan) pc s (.call name ts args ws) := by
  cases ws with
  | cons w rest =>
    change (true && (VacantSuffix.put? s.vacancy (.call name ts args (w :: rest))).isNone) = true
    cases s.vacancy <;> rfl
  | nil =>
    have notPut : VacantSuffix.put? s.vacancy (.call name ts args []) = none := by cases s.vacancy <;> rfl
    simp only [refuses, notPut, Option.isNone_none, Bool.and_true, Proc.mayRefuse, Bool.not_eq_true']
    cases quiet : (env p d plan).withoutErr name
    · rfl
    obtain ⟨_, source, fixed⟩ := selected_exit quiet chosen
    cases Option.some.inj (source.symm.trans hit)
    have localBody : callee.decl.nativeLeaf = none :=
      Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp impl).1
    simp [Proc.fixedExit, Proc.withoutRefusal, localBody] at fixed
    obtain ⟨bound, ins⟩ := Array.getElem?_eq_some_iff.mp returned
    have no := fixed.2.2 k bound
    rw [ins] at no
    contradiction

/-- Compose a caller prefix with a selected body's ordinary return. Even
    when the caller has omitted the refusal edge, every return instruction
    in every selectable body leads to a valid successor of the caller's
    path. Type arguments used to select a binding can be instantiated. -/
theorem Path.resume (path : Path (env p d plan) code pc s)
    (fetch : code[pc]? = some (.step (.call name ts args ws) yes no))
    (chosen : p.methods.select ⟨name, types⟩ = .ok target)
    (hit : p.findProc? target.name = some callee) (impl : body callee)
    {k : Nat} (returned : callee.code[k]? = some (.ret ok)) :
    Path (env p d plan) code (if ok then yes else no)
      (advance (env p d plan) s (.call name ts args ws) ok) := by
  cases ok with
  | true => exact path.next fetch .success
  | false => exact path.next fetch (.refusal (returned_refusal chosen hit impl returned))

/-- Every assignment satisfying the entry and successor constraints covers
    every path. Forgetting a vacancy fact at a join can add a refusal edge. -/
theorem path_covered (sol : Flow.Solution g code table) (nonempty : 0 < code.size)
    (path : Path g code pc s) : pc < code.size ∧ Flow.Accepts g table pc s := by
  induction path with
  | enter => exact ⟨nonempty, sol.entry nonempty⟩
  | next _ fetch next ih =>
    obtain ⟨_, before, here, fit⟩ := ih
    obtain ⟨out, edge, weak⟩ := next.weaker fit
    obtain ⟨bound, after, there, merged⟩ := sol.next _ before _ here fetch _ out edge
    exact ⟨bound, after, there, weak.trans merged⟩

/-- For each slot on an individual path the masks either describe its state
    exactly, or omit a parentless value the declaration permits forgetting.
    Both arms rule out invented live values and invented unwind entries. -/
structure PathMasks (g : Env) (q : CheckedProc) (pc : Nat) (s : Point) : Prop where
  width : s.frame.size = g.slots.size
  present : q.occupancy[pc]?.isSome
  distinct : (q.unwindAt pc).Nodup
  bounded : ∀ i ∈ q.unwindAt pc, i < s.frame.size
  slots : ∀ i held, s.frame[i]? = some held →
    (∀ parent ∈ held.parents, parent < s.frame.size) ∧
    ((q.occupiedAt pc i = occupied held ∧ (i ∈ q.unwindAt pc ↔ NeedsUnwind g i held)) ∨
     (forgettable (g.slot i) ∧ held.parents = [] ∧ q.occupiedAt pc i = false ∧ i ∉ q.unwindAt pc))

private theorem masks_on_path (recorded : Recorded g q pc b) (fit : Weaker g a b) :
    PathMasks g q pc a := by
  obtain ⟨present, width, distinct, bounded, marks⟩ := recorded
  have size := fit.1.1.trans width.symm
  refine ⟨fit.1.1, present, distinct, ?_, ?_⟩
  · simpa [size] using bounded
  intro i held hit
  have hi : i < b.frame.size := size ▸ (Array.getElem?_eq_some_iff.mp hit).1
  have indexed := getElem?_pos b.frame i hi
  obtain ⟨roots, occ, unwind⟩ := marks (b.frame[i], i)
    (List.mem_zipIdx_iff_getElem?.mpr (by simp only [Array.getElem?_toList, indexed]))
  have weak := fit.1.get i
  simp only [hit, indexed, Option.getD_some] at weak
  refine ⟨fun k parent => size.symm ▸ roots k (States.parents weak parent), ?_⟩
  rcases weak with eq | ⟨forget, unknown, parents⟩ | ⟨read, _, widened, _⟩
  · rw [eq]
    exact .inl ⟨occ, unwind⟩
  · refine .inr ⟨forget, parents, ?_, ?_⟩
    · rw [occ, unknown]; rfl
    rw [unwind, unknown]
    simp [occupied]
  · have before := reader_occupied read
    have after := reader_occupied (States.unprojected_reader widened)
    exact .inl ⟨occ.trans (after.trans before.symm), by simpa [NeedsUnwind, before, after] using unwind⟩

/-- The permission and operand checks at one site, with the frame and
    cleanup requirements that hold for an individual incoming path. -/
structure PathSite (g : Env) (n : Notes) (q : CheckedProc) (pc : Nat) (s : Point) : Prop where
  masks : PathMasks g q pc s
  instruction : ∃ ins, q.code[pc]? = some ins ∧ Permitted g n q pc ins ∧ PathLocal g s ins

/-- Typing of the annotated graph entails the path-sensitive site judgment
    in every declared body, including both ordinary call continuations. -/
theorem typed_path (typed : WellTyped p root n) (member : q ∈ p.procs) (impl : body q)
    (path : Path (env p q.decl n.plan) q.code pc s) : PathSite (env p q.decl n.plan) n q pc s := by
  have h := (typed.atProc q member).2
  rw [if_pos impl] at h
  obtain ⟨bound, b, hit, fit⟩ := path_covered (Flow.explicit typed member impl) h.1 path
  obtain ⟨recorded, ins, fetched, allowed, valid, _⟩ := h.2.2 pc bound b hit
  exact ⟨masks_on_path recorded fit, ins, fetched, allowed, path_local_of_weaker fit valid⟩

private theorem implicit_path (h : Implicit p root plan n) (member : q ∈ p.procs) (impl : body q)
    (path : Path (env p q.decl plan) q.code pc s) : PathSite (env p q.decl plan) n q pc s := by
  rw [← h.fixed] at path ⊢
  exact typed_path h.typed member impl path

/-- The ordinary proof reader checks the masks carried by the input graph.
    Its promise for all paths is stated at the compiler's selected plan. -/
theorem certified_path (cert : certify p root = .ok proof) (member : q ∈ p.procs) (impl : body q)
    (path : Path (env p q.decl (CallFrame.infer p)) q.code pc s) :
    PathSite (env p q.decl (CallFrame.infer p)) proof.val q pc s :=
  implicit_path (certifyWith_sound cert) member impl path

/-- A successful declaration report supplies one typing for all entries.
    Each instruction reached on each path has its operand permissions,
    required backing and valid occupancy and unwind records. -/
theorem declaration_paths (report : declarationStatus p = some (.string "proved")) :
    let plan := CallFrame.infer p
    ∃ n, ∀ q ∈ p.procs, body q → Implicit p q.decl.name plan n ∧
      ∀ pc s, Path (env p q.decl plan) q.code pc s → PathSite (env p q.decl plan) n q pc s := by
  obtain ⟨_, n, h⟩ := declaration_proved_iff.mp report
  exact ⟨n, fun _ mem impl => ⟨reroot h mem impl, fun _ _ path => implicit_path h mem impl path⟩⟩

end ViveProofs.Typing
