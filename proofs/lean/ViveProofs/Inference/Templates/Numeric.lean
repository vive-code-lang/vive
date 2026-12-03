-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Queries
import Vive.Surface.Elaboration.Calls

/-! A restriction on a numeric binder forces its cell to a
    declared domain before specialization. Every live template
    request carries such a restriction from its call site. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Parser (Reads reads_bind)
open Persistence (Progress HasRequirements Preserving)

def Numeric (q : Problem) (v : Var) :=
  ∃ t, (q.store.typeOf v).1 = some t ∧ (q.env.domain t).isSome = true

theorem Numeric.grow (h : Numeric q v) (later : Progress q z) : Numeric z v :=
  let ⟨t, val, num⟩ := h
  ⟨t, later.known val, by rw [later.env]; exact num⟩

private theorem numeric_check (plain : q.binder? = none) (ok : Reads (checkConstraint path (.numeric site i)) q () z) :
    Numeric z i := by
  have step := (Persistence.checkConstraint_keeps ..).success ok
  apply Numeric.grow (later := step)
  unfold Reads checkConstraint at ok
  simp only [Constraint.subject] at ok
  cases e : (q.store.typeOf i).1 with
  | none => simp only [e] at ok; cases ok
  | some ty =>
    refine ⟨ty, e, ?_⟩
    by_cases no : (q.env.domain ty).isSome
    · exact no
    simp [e, Constraint.checkType, plain, no] at ok
    cases ok

private theorem check_same (ok : Reads (checkConstraint p c) q () z) : z.constraints = q.constraints := by
  unfold Reads checkConstraint at ok
  dsimp only at ok
  repeat' first | (cases ok <;> rfl) | split at ok

def Passed (q : Problem) (checks : List (String × Constraint)) :=
  ∀ path site i, (path, Constraint.numeric site i) ∈ checks → Numeric q i

private theorem many (checks : List (String × Constraint)) (plain : q.binder? = none)
    (ok : Reads (checks.foldlM (fun _ (path,c) => checkConstraint path c) ()) q () z) :
    Progress q z ∧ z.constraints = q.constraints ∧ Passed z checks := by
  induction checks generalizing q with
  | nil => cases ok; exact ⟨.refl _, rfl, by simp [Passed]⟩
  | cons entry rest ih =>
    obtain ⟨path, c⟩ := entry
    rw [List.foldlM_cons] at ok
    obtain ⟨_, _, one, tail⟩ := (reads_bind ..).mp ok
    have first := (Persistence.checkConstraint_keeps ..).success one
    obtain ⟨later, same, sites⟩ := ih (first.carries.binder.trans plain) tail
    refine ⟨first.then later, same.trans (check_same one), ?_⟩
    intro p s v mem
    rcases List.mem_cons.mp mem with hits | mem
    · cases hits
      exact (numeric_check plain one).grow later
    · exact sites _ _ _ mem

private theorem restrictions (ok : Reads solveConstraints q () z) (plain : q.binder? = none) :
    Passed z z.constraints.toList := by
  unfold Reads solveConstraints at ok
  cases d : Defaults.solve q.store q.defaults with
  | error e => rw [d] at ok; cases ok
  | ok store =>
    rw [d] at ok
    let u := {q with store}
    have run : Reads (checkUses q.constraints) u () z := ok
    unfold checkUses at run
    rw [← Array.foldlM_toList] at run
    obtain ⟨_, eq, passed⟩ := many q.constraints.toList (q := u) plain run
    rw [eq]
    exact passed

structure Ready (q : Problem) : Prop where
  plain : q.binder? = none
  required : HasRequirements q
  numeric : ∀ req ∈ q.templateCalls, Numeric q req.variable

theorem solved (ok : Reads solveConstraints q () z) (plain : q.binder? = none) (init : HasRequirements q) :
    Ready z := by
  have step := (Persistence.solve_keeps.success ok).carries
  have valid := step.requests init
  refine ⟨step.binder.trans plain, valid, ?_⟩
  intro req mem
  obtain ⟨path, bound⟩ := valid req mem
  exact restrictions ok plain path req.site _ (Array.mem_toList.mpr bound)

theorem Ready.grow (h : Ready q) (later : Progress q z) (requests : z.templateCalls = q.templateCalls) : Ready z :=
  ⟨later.carries.binder.trans h.plain, later.carries.requests h.required,
    fun r hit => (h.numeric r (requests ▸ hit)).grow later⟩

def Argument (q : Problem) (req : TemplateCall) (a : Ty) :=
  (q.env.domain a).isSome = true ∧ ∀ σ, Model q.store σ → σ req.variable = a

theorem argument_iff (ready : Ready q) (req : TemplateCall) (mem : req ∈ q.templateCalls) (a : Ty) :
    (∃ z, Reads (Calls.instanceArgument req) q a z) ↔ Argument q req a := by
  unfold Calls.instanceArgument
  rw [(Persistence.Decides.known ..).answer]
  change (q.store.typeOf req.variable).1 = some a ↔ _
  constructor
  · intro got
    obtain ⟨t, same, domain⟩ := ready.numeric req mem
    cases Option.some.inj (same.symm.trans got)
    exact ⟨domain, (Unification.known_iff ..).mp got⟩
  · exact fun h => (Unification.known_iff ..).mpr h.2

theorem argument_unique (x : Argument q req a) (y : Argument q req b) : a = b :=
  Option.some.inj (((Unification.known_iff ..).mpr x.2).symm.trans ((Unification.known_iff ..).mpr y.2))

theorem has_argument (h : Ready q) (mem : req ∈ q.templateCalls) : ∃ a, Argument q req a :=
  let ⟨a, val, declared⟩ := h.numeric req mem
  ⟨a, declared, (Unification.known_iff ..).mp val⟩

end ViveProofs.Inference.Templates
