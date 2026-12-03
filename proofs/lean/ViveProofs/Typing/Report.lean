-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage
import ViveProofs.Typing.Principal

/-! The declaration coverage query picks the first procedure with a body
    and certifies the graph from that name. The existence of a typing is
    independent of which body supplies the entry. -/

namespace ViveProofs.Typing

open Vive.Core Vive.Core.Typing
open Vive.Compiler.Coverage (declaredTyping)
open Vive.JsonOutput (Value)

private theorem find_body (qs : List CheckedProc) (member : q ∈ qs)
    (names : (qs.map (·.decl.name)).Nodup) :
    qs.find? (·.decl.name == q.decl.name) = some q := by
  induction qs with
  | nil => contradiction
  | cons a qs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp names
    rcases List.mem_cons.mp member with rfl | later
    · simp
    have different : a.decl.name ≠ q.decl.name :=
      fun eq => fresh (by dsimp; rw [eq]; exact List.mem_map_of_mem later)
    simpa [different] using ih later rest

/-- Each annotated typing can be used at any other entry with a body.
    All annotations and the preservation plan remain the same. -/
theorem reroot (typed : Implicit p root plan n) (member : q ∈ p.procs) (impl : body q) :
    Implicit p q.decl.name plan n := by
  have hit : p.findProc? q.decl.name = some q := by
    rw [Checked.findProc?_eq]
    exact find_body _ member typed.typed.procedures
  exact {typed with typed := {typed.typed with entry := ⟨q, hit, impl⟩}}

private def field (name : String) : Value → Option Value
  | .object fields => fields.lookup name
  | _ => none

/-- Read the declaration's status from the JSON value produced by coverage.
    Text rendering and transport occur after this query. -/
def declarationStatus (p : Checked) : Option Value :=
  (field "typing" (declaredTyping p)).bind (field "status")

private theorem declarationStatus_iff (first : (p.procs.filter body).head? = some q) :
    declarationStatus p = some (.string "proved") ↔ (certify p q.decl.name).isOk := by
  simp only [declarationStatus, declaredTyping, first]
  cases certify p q.decl.name
  · change some (Value.string "unsupported") = _ ↔ false = true
    simp
  · change some (Value.string "proved") = _ ↔ true = true
    simp

/-- The declaration report labels typing as proved exactly when the graph
    admits an implicit typing at some root. In particular, the empty graph
    has no such typing. -/
theorem declaration_proved_iff :
    declarationStatus p = some (.string "proved") ↔ ∃ root n, Implicit p root (CallFrame.infer p) n := by
  cases first : (p.procs.filter body).head? with
  | none =>
    constructor
    · simp only [declarationStatus, declaredTyping, first]
      change some (Value.string "no bodies") = _ → _
      simp
    · rintro ⟨_, _, typed⟩
      obtain ⟨q, hit, impl⟩ := typed.typed.entry
      rw [Checked.findProc?_eq] at hit
      have mem := List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hit, impl⟩
      simp [List.head?_eq_none_iff.mp first] at mem
  | some q =>
    rw [declarationStatus_iff first, certify_iff]
    constructor
    · exact fun ⟨n, typed⟩ => ⟨_, n, typed⟩
    · rintro ⟨_, n, typed⟩
      rw [List.head?_eq_getElem?] at first
      obtain ⟨mem, impl⟩ := List.mem_filter.mp (List.mem_of_getElem? first)
      exact ⟨n, reroot typed mem impl⟩

/-- The report says “proved” exactly when some masks admit a typing
    and the stored masks agree with the entry and transfer constraints. -/
theorem declaration_faithful_iff :
    declarationStatus p = some (.string "proved") ↔
      (∃ root, Resolved p root (CallFrame.infer p)) ∧ MaskFidelity p (CallFrame.infer p) := by
  rw [declaration_proved_iff]
  simp only [← certify_iff, certify_iff_faithful, exists_and_right]

end ViveProofs.Typing
