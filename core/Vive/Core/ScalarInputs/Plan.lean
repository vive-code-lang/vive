import Vive.Core.FormalPlan
import Vive.Core.ScalarInputs.Forwarding

namespace Vive.Core.ScalarInputs

abbrev WordSlots := Array (Option (List Formal))

def initial (proc : CheckedProc) : WordSlots :=
  let args := proc.decl.args.toArray
  let allowed := allowedSlots args proc
  args.mapIdx fun i arg => if arg.ty == .word && allowed i then some [] else none

@[inline] def pass (name : String) (window : Nat → Bool) (slots : WordSlots) (pos : Nat × Nat) :=
  let (a,j) := pos
  match slots[a]? with
  | some (some needs) => slots.set! a (if window j then none else some ((name,j) :: needs))
  | _ => slots

def wordStep (slots : WordSlots) : Instr → WordSlots
  | .step (.call name _ args windows) .. =>
    args.zipIdx.foldl (pass name (fun j => windows.any (·.position == j))) slots
  | .step op .. =>
    match clobbers true op with
    | some changed => changed.foldl (fun rows i => rows.setIfInBounds i none) slots
    | none => #[]
  | _ => slots

/-- Scan the body once. Writes discard a formal, and calls record the positions
    that must retain it for the caller to use its input value. -/
def wordRules (proc : CheckedProc) : FormalPlan.Rules :=
  let slots := initial proc
  if slots.all Option.isNone then [] else
    let result := proc.code.foldl wordStep slots
    result.toList.zipIdx.filterMap fun (needs,i) => needs.map (i,·)

def planFormals (plan : FormalPlan.Plan) : List Formal :=
  plan.flatMap fun (name,positions) => positions.map (name,·)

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
  simp only [clobbers, unknown]
  apply Bool.eq_iff_iff.mpr
  cases op <;> try contradiction
  all_goals simp [SlotUse.fold, SlotUse.disjoint, Operation.foldOperands,
    Operation.traverse, SlotUse.argUses, List.contains_iff_mem] <;> omega

theorem primitiveKeeps_eq (i : Nat) (op : Op) :
    primitiveKeeps i op = (clobbers true op).any (fun ds => !ds.contains i) := by
  cases h : written true op with
  | none => simp only [primitiveKeeps, h, clobbers_unlisted h]
  | some ds => simp [primitiveKeeps, clobbers, h]

private def primitiveGroup (slots : List Nat) (members : Std.HashSet Nat) (op : Op) : Bool :=
  match clobbers true op with
  | some changed => changed.all fun i => !members.contains i
  | none => slots.isEmpty

private theorem primitiveGroup_eq (slots : List Nat) (op : Op) :
    primitiveGroup slots (.ofList slots) op = slots.all (fun i => primitiveKeeps i op) := by
  simp only [primitiveGroup, primitiveKeeps_eq]
  cases clobbers true op with
  | none => cases slots <;> rfl
  | some changed => simpa only [Option.any_some, Std.HashSet.contains_ofList] using disjoint_eq changed slots

private def permitsGroup (formals : Std.HashSet Formal) (slots : List Nat) (members : Std.HashSet Nat) : Instr → Bool
  | .step (.call name _ args windows) .. => args.zipIdx.all fun (a,j) =>
    !members.contains a || (formals.contains (name,j) && !windows.any (·.position == j))
  | .step op .. => primitiveGroup slots members op
  | _ => true

private theorem permitsGroup_eq (formals : List Formal) (slots : List Nat) (instr : Instr) :
    permitsGroup (.ofList formals) slots (.ofList slots) instr = slots.all (fun i => permits formals i instr) := by
  cases instr with
  | step op yes no =>
    cases op <;> simp only [permitsGroup,permits]
    case call name _ args windows =>
      simp only [Std.HashSet.contains_ofList]
      exact calls_eq slots args.zipIdx (fun j => formals.contains (name,j) && !windows.any (·.position == j))
    all_goals exact primitiveGroup_eq slots _
  | jump _ | ret _ | fault => simp [permitsGroup,permits]

/-- Resolve the procedure once and check its kept positions together. -/
private def validatesGroup (workers : Std.HashMap String CheckedProc) (formals : Std.HashSet Formal)
    (group : String × List Nat) : Bool :=
  group.2.isEmpty || (workers[group.1]?).any fun proc =>
    let allowed := allowedSlots proc.decl.args.toArray proc
    let members := Std.HashSet.ofList group.2
    group.2.all allowed && proc.code.all (permitsGroup formals group.2 members)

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
      simp only [validates,found,Option.any_some,Bool.and_eq_true,List.all_eq_true,Array.all_eq_true,permitsGroup_eq,allowedSlots_eq]
      exact ⟨fun ⟨allowed,kept⟩ i hi => ⟨allowed i hi,fun pc hpc => kept pc hpc i hi⟩,
        fun each => ⟨fun i hi => (each i hi).1,fun pc hpc i hi => (each i hi).2 pc hpc⟩⟩

/-- Share the procedure and position indexes across the entire certificate. -/
private def validatesPlan (p : Checked) (plan : FormalPlan.Plan) :=
  plan.isEmpty || plan.all (validatesGroup p.proceduresByName (.ofList (planFormals plan)))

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

/-- Check the closed set with the same per-instruction rule used for named inputs. -/
def buildPlan (p : Checked) : FormalPlan.Plan :=
  let plan := FormalPlan.solve (p.procs.map fun proc => (proc.decl.name,wordRules proc))
  if validatesPlan p plan then plan else []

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

/-- A selected trusted leaf receives a word which stays live on both returns.
    Only vacant formals can receive a provider writeback. -/
theorem buildPlan_foreign_input (p : Checked) {name : String} {i : Nat} {leaf : CheckedProc}
    (selected : (name,i) ∈ planFormals (buildPlan p)) (found : p.findProc? name = some leaf)
    (foreign : leaf.decl.nativeLeaf.isSome) :
    Foreign.retainedInput leaf.decl i = true ∧
      ∀ s ok, (s,i) ∉ Foreign.exitWrites leaf.decl (vacantParams leaf.decl.args.zipIdx) ok := by
  have valid := List.all_eq_true.mp (buildPlan_closed p) (name,i) selected
  change (p.findProc? name).any (fun proc =>
    eligible proc i && proc.code.all (permits (planFormals (buildPlan p)) i)) = true at valid
  rw [found] at valid
  simp only [Option.any_some, Bool.and_eq_true] at valid
  have retained := valid.1
  rw [eligible, if_pos foreign] at retained
  refine ⟨retained, ?_⟩
  intro s ok copied
  obtain ⟨slot,vacant,_⟩ := Foreign.mem_exitWrites.mp copied
  simp [Foreign.retainedInput, foreign, slot, vacant] at retained

end Vive.Core.ScalarInputs
