-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Readiness.Storage
import Vive.Core.Reference.Typing.Projection
import Vive.Core.Reference.FrameOccupancy.Ready.Scalar
import Vive.Core.Reference.FrameOccupancy.Scalar

/-! Integer, Boolean, IEEE and projection operations on the typed
    frame. A successful result has the destination's physical layout.
    An ordinary refusal carries the incoming slots. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (ScalarInputs IntegerOperand WordOperand layout layout_integer Layout Fact Shaped scalarPlace scalarLayout NumericInputs)

variable {resources : Resources}

private theorem int_arg (domain : t.intDomain? = some src) (type_ : Env.intArg g t src assign x)
    (regs : ∀ i ∈ registers x, Holds f i true) : IntegerOperand (row g f) x := by
  cases x with
  | lit => trivial
  | reg i =>
    have present := live_fact (g := g) (regs i List.mem_cons_self)
    simp only [IntegerOperand, present, type_.2, layout_integer domain, Layout.integer]
    split <;> first | exact .inl (.inr rfl) | exact .inr (.inr rfl)

private theorem tag_input (read : t.tagAccess? (findDecl? rs Record.name) origin = some b) :
    accepts rs t (.variant b) := by
  unfold Ty.tagAccess? at read
  split at read <;> try contradiction
  rename_i n args named
  obtain ⟨r, found, visible⟩ := Option.bind_eq_some.mp read
  obtain ⟨_, legal, result⟩ := Option.bind_eq_some.mp visible
  have allowed : !r.isHostOwned && !r.cases.isEmpty && (r.canOpenFrom (some origin) || r.openCases) := by
    unfold guard at legal
    split at legal <;> first | assumption | contradiction
  obtain ⟨⟨plain,cases_⟩,_⟩ := (show (r.isHostOwned = false ∧ r.cases.isEmpty = false) ∧ _ from
    by simpa only [Bool.and_eq_true,Bool.not_eq_true'] using allowed)
  have lookup : rs.find? (·.name == n) = some r := by simpa [findDecl?] using found
  cases Option.some.inj result
  cases t <;> cases named <;> simp [accepts,layout,lookup,plain,cases_,FrameOccupancy.Composition.StorageRead.accepts]

theorem scalar_inputs (types : HasOperands g (.scalar d expr)) (reads : Reads g f (.scalar d expr)) :
    ScalarInputs g.records (row g f) expr := by
  have refs := sources reads
  have ws := wordArgs types reads
  have shape := types.1
  cases expr <;> simp only [Shape, Scalar] at shape
  case integer op x y =>
    obtain ⟨_, _, src, domain, _, a, b⟩ := shape
    have regs := reads.1
    operand_facts at regs
    refine ⟨int_arg domain a regs.2, ?_⟩
    rcases b with ⟨_, rfl⟩ | ⟨_, typed⟩
    · trivial
    unfold Env.rightArg at typed
    split at typed
    · cases y with
      | lit _ => trivial
      | reg i =>
        obtain ⟨count,base⟩ := Option.isSome_iff_exists.mp typed.2
        exact int_arg (assign := false) base ⟨typed.1,rfl⟩ regs.1
    exact int_arg domain typed regs.1
  case boolSet => trivial
  case ofInt p r x =>
    obtain ⟨_,src,domain,_,typed⟩ := shape
    have regs := reads.1
    operand_facts at regs
    exact int_arg domain typed regs
  case octetOfWord | fromBits =>
    specialize ws rfl
    operand_facts at ws
    exact ws
  case tag i b =>
    operand_facts at refs
    exact storage_input refs (tag_input shape.2)
  case project i path =>
    operand_facts at refs
    simp only [ScalarInputs, refs, project_layout shape]
    rfl
  all_goals
    operand_facts at refs
    simp [ScalarInputs, NumericInputs, WordOperand, refs, shape, Fact.fits, Fact.kind, Fact.present, layout]

/-- Reading the classifier's scalar instruction always returns its
    evaluated value or its ordinary refusal. -/
theorem Realizes.scalarResult (state : Realizes g f s)
    (types : HasOperands g (.scalar d expr)) (reads : Reads g f (.scalar d expr)) :
    ∃ value, Reference.scalarResult s expr = .ok value :=
  (state.forget.facts (args := #[])).scalarResult (scalar_inputs types reads)


private theorem stored_kind (k : Layout) : (Fact.store k).kind = some k := by cases k <;> rfl

private theorem scalar_kind (shape : Scalar g (g.ty d) expr) (refs : Sources g f (.scalar d expr)) :
    (scalarPlace g.records (row g f) expr).kind = some (layout g.records (g.ty d)) := by
  cases expr <;> simp only [Scalar] at shape
  case project i path =>
    operand_facts at refs
    simp only [scalarPlace, refs, project_layout shape, Option.map_some, Option.getD_some]
    exact stored_kind _
  case copy i =>
    operand_facts at refs
    simp only [scalarPlace, refs, shape, Fact.kind]
  case integer op a b =>
    simp only [scalarPlace, scalarLayout, Fact.kind]
    have goal := shape.1
    split at goal
    · rw [goal.1, goal.2]
      have word : Layout.integer .word = .word := by decide
      exact congrArg some word
    · rw [layout_integer goal]
  case toInt => rw [layout_integer shape.1]; rfl
  all_goals simp only [scalarPlace, scalarLayout, shape, Fact.kind, layout]

theorem Realizes.scalarValue (h : Realizes g f s)
    (types : HasOperands g (.scalar d expr)) (reads : Reads g f (.scalar d expr))
    (computed : Reference.scalarResult s expr = .ok (some v)) :
    Shaped g.records (layout g.records (g.ty d)) v := by
  have ok := (h.facts (args := #[])).scalar computed
  obtain ⟨_, same, typed⟩ := Fact.shaped ok (.inr (scalar_kind types.1 (sources reads)))
  cases Option.some.inj same
  exact typed

/-- A successful scalar instruction updates the destination's static
    state before the successor context is weakened. -/
theorem scalar_writes : result g f (.scalar d expr) true =
    f.setIfInBounds d (writeState g (.scalar d expr) d) := by
  cases expr <;> dsimp only [result, updates] <;> operand_facts at ⊢

theorem Realizes.scalar (h : Realizes g f s)
    (types : HasOperands g (.scalar d expr)) (reads : Reads g f (.scalar d expr))
    (run : runOp policy s m (.scalar d expr) = .ok out) :
    Realizes g (result g f (.scalar d expr) out.ok) out.slots := by
  obtain ⟨v, computed, issued⟩ := Result.bind_ok run
  cases v <;> cases issued
  · exact h
  · rw [scalar_writes]
    exact h.write (writeState_occupied _ _ _) (h.scalarValue types reads computed)

end Vive.Core.Reference.Typed
