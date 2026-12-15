-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Rules
import Vive.Core.IR.Traversal

/-! Relate the grouped word-input check to the per-formal rule. -/
namespace Vive.Core.ScalarInputs

private theorem disjoint_eq (xs ys : List Nat) :
    (xs.all fun x => !ys.contains x) = (ys.all fun y => !xs.contains y) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true]
  exact ⟨fun h i hi hj => h i hj hi,fun h i hi hj => h i hj hi⟩

private theorem calls_eq (slots : List Nat) (actuals : List (Nat × Nat)) (allowed : Nat → Bool) :
    (actuals.all fun (a,j) => !slots.contains a || allowed j) =
      (slots.all fun i => actuals.all fun (a,j) => a != i || allowed j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro h i hi pair hp
    rcases pair with ⟨a,j⟩
    by_cases same : a = i
    · subst a
      simpa [hi] using h (i,j) hp
    · simp [same]
  · intro h pair hp
    rcases pair with ⟨a,j⟩
    by_cases present : a ∈ slots
    · simpa [present] using h a present (a,j) hp
    · simp [present]

/-- On either edge, the batched footprint answers the same question as
    checking each slot separately. -/
theorem clobbers_unlisted (unknown : written ok op = none) :
    (clobbers ok op).any (fun ds => !ds.contains i) = SlotUse.disjoint i op := by
  unfold SlotUse.disjoint
  split <;> try contradiction
  simp only [clobbers, unknown]
  cases op.implicitFrame <;> try rfl
  unfold SlotUse.fold
  apply Operation.foldOperands_rel op (fun (xs : List Nat) (b : Bool) => (!xs.contains i) = b)
  · rfl
  · intro role j xs b h
    apply Bool.eq_iff_iff.mpr
    simp [← h, and_comm, eq_comm (a := j) (b := i)]
  · intro arg xs b h
    apply Bool.eq_iff_iff.mpr
    cases arg <;> simp [SlotUse.argUses, ← h, and_comm]

theorem primitiveKeeps_eq (i : Nat) (op : Op) :
    primitiveKeeps i op = (clobbers true op).any (fun ds => !ds.contains i) := by
  cases h : written true op with
  | none => simp only [primitiveKeeps, h, clobbers_unlisted h]
  | some ds => simp [primitiveKeeps, clobbers, h]

private theorem primitiveGroup_eq (slots : List Nat) (op : Op) :
    primitiveGroup d (.ofList slots) op = slots.all (fun i => formalKeeps d i op) := by
  unfold primitiveGroup
  split
  · apply Bool.eq_iff_iff.mpr
    simp [formalKeeps,List.all_eq_true,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  rename_i other
  simp only [formalKeeps, other, primitiveKeeps_eq]
  cases clobbers true op with
  | none => rw [Std.HashSet.isEmpty_ofList]; cases slots <;> rfl
  | some changed => simpa only [Option.any_some, Std.HashSet.contains_ofList] using disjoint_eq changed slots

private theorem permitsGroup_eq (formals : List Formal) (slots : List Nat) (instr : Instr) :
    permitsGroup d (.ofList formals) (.ofList slots) instr = slots.all (fun i => permits d formals i instr) := by
  unfold permitsGroup
  split
  · rename_i name types args windows yes no
    simp only [permits,permitsWith, Std.HashSet.contains_ofList]
    exact calls_eq slots args.zipIdx (fun j => formals.contains (name,j) && !windows.any (·.position == j))
  · rename_i op yes no other
    simpa only [permits,permitsWith, other] using primitiveGroup_eq slots op
  · rename_i other single
    simp [permits,permitsWith, other, single]

private theorem validatesGroup_eq (p : Checked) (formals : List Formal) (name : String) (positions : List Nat) :
    validatesGroup p.proceduresByName (.ofList formals) (name,positions) =
      positions.all (fun i => validates p formals (name,i)) := by
  cases positions with
  | nil => rfl
  | cons first more =>
    simp only [validatesGroup,List.isEmpty_cons,Bool.false_or,Checked.proceduresByName_eq]
    cases found : p.findProc? name with
    | none => simp only [validates,found,Option.any_none,List.all_cons,Bool.false_and]
    | some proc =>
      apply Bool.eq_iff_iff.mpr
      simp only [validates,found,Option.any_some,Bool.and_eq_true,List.all_eq_true,Array.all_eq_true,permitsGroup_eq,withAllowedSlots_eq]
      exact ⟨fun ⟨allowed,kept⟩ i hi => ⟨allowed i hi,fun pc hpc => kept pc hpc i hi⟩,
        fun each => ⟨fun i hi => (each i hi).1,fun pc hpc i hi => (each i hi).2 pc hpc⟩⟩

private theorem groups_eq (p : Checked) (plan : FormalPlan.Plan) :
    validatesPlan p plan = (planFormals plan).all (validates p (planFormals plan)) := by
  by_cases empty : plan = []
  · subst plan; rfl
  simp only [validatesPlan,List.isEmpty_eq_false_iff.mpr empty,Bool.false_or]
  let formals := planFormals plan
  change plan.all (validatesGroup p.proceduresByName (.ofList formals)) =
    (plan.flatMap fun (name,slots) => slots.map (name,·)).all (validates p formals)
  simp only [List.all_flatMap,List.all_map]
  apply congrArg (List.all plan)
  funext group
  rcases group with ⟨name,positions⟩
  exact validatesGroup_eq p formals name positions

theorem checkedPlan (p : Checked) :
    let plan := FormalPlan.solve (p.procs.map fun proc => (proc.decl.name,wordRules proc))
    buildPlan p = if (planFormals plan).all (validates p (planFormals plan)) then plan else [] := by
  simp only [buildPlan,groups_eq]

theorem buildPlan_closed (p : Checked) :
    (planFormals (buildPlan p)).all (validates p (planFormals (buildPlan p))) = true := by
  rw [checkedPlan]
  split
  · assumption
  · rfl

theorem approved {p : Checked} {fs : List Formal} (closed : fs.all (validates p fs))
    (member : (n,i) ∈ fs) (found : p.procs.find? (·.decl.name == n) = some q) :
    eligible q i ∧ q.code.all (permits q.decl fs i) := by
  simpa [validates,found] using List.all_eq_true.mp closed (n,i) member

/-- A selected trusted leaf receives a word which stays live on both returns.
    Only vacant formals can receive a provider writeback. -/
theorem buildPlan_foreign_input (p : Checked) {name : String} {i : Nat} {leaf : CheckedProc}
    (selected : (name,i) ∈ planFormals (buildPlan p)) (found : p.findProc? name = some leaf)
    (foreign : leaf.decl.nativeLeaf.isSome) :
    Foreign.retainedInput leaf.decl i = true ∧
      ∀ s ok, (s,i) ∉ Foreign.exitWrites leaf.decl (vacantParams leaf.decl.args.zipIdx) ok := by
  rw [Checked.findProc?_eq] at found
  have retained := (approved (buildPlan_closed p) selected found).1
  rw [eligible, if_pos foreign, Bool.and_eq_true] at retained
  refine ⟨retained.1, ?_⟩
  intro s ok copied
  obtain ⟨slot,vacant,_⟩ := Foreign.mem_exitWrites.mp copied
  simp [Foreign.retainedInput, foreign, slot, vacant] at retained

end Vive.Core.ScalarInputs
