import Vive.Values.RecordValidationBounds

namespace Vive.Values.RecordValidation

private abbrev Words := Nat → UInt64
private abbrev View := ByteLayout → UInt64 → UInt64

private def arg (slots : Words) : Arg → UInt64
  | .lit n => n
  | .reg i => slots i

private def value (fixed : Bool) (origin : UInt64) (view : View) (slots : Words) : RowOp → UInt64
  | .copy _ a => arg slots a
  | .binary op _ a b => op.eval (arg slots a) (arg slots b)
  | .read _ i offset layout _ => view layout (if fixed then origin + UInt64.ofNat offset else slots i)

private def step (fixed : Bool) (origin : UInt64) (view : View) (slots : Words) (op : RowOp) : Words :=
  fun i => if i = op.destination then value fixed origin view slots op else slots i

private def agrees (origin : UInt64) (slots : Words) (facts : Offsets) :=
  ∀ i d, facts[i]? = some d → slots i = origin + UInt64.ofNat d

private theorem relative_value {facts slots origin} (h : agrees origin slots facts)
    (op : RowOp) (view : View) {offset} (rel : op.resultOffset facts = some offset) :
    value false origin view slots op = origin + UInt64.ofNat offset := by
  cases op with
  | read => simp [RowOp.resultOffset] at rel
  | copy dst a =>
    cases a with
    | lit => simp [RowOp.resultOffset] at rel
    | reg i => exact h i offset rel
  | binary fn dst a b =>
    cases fn <;> try {simp [RowOp.resultOffset] at rel}
    case add =>
      cases a <;> cases b <;> simp [RowOp.resultOffset] at rel
      all_goals
        obtain ⟨d,prior,rfl⟩ := rel
        simp only [value,arg,IR.Bin.eval,h _ _ prior,UInt64.ofNat_add,UInt64.ofNat_toNat]
        ac_rfl

private theorem step_agrees {origin slots facts} (h : agrees origin slots facts) (op : RowOp) (view : View) :
    agrees origin (step false origin view slots op) (op.updateOffsets facts) := by
  intro i d found
  by_cases same : op.destination = i
  · subst i
    cases result : op.resultOffset facts with
    | none => simp [RowOp.updateOffsets,result] at found
    | some offset =>
      have eq : offset = d := by simpa [RowOp.updateOffsets,result] using found
      subst d
      simpa [step] using relative_value h op view result
  · have old : facts[i]? = some d := by
      cases result : op.resultOffset facts <;>
        simpa [RowOp.updateOffsets,result,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase,same] using found
    simpa [step,Ne.symm same] using h i d old

private theorem fixed_step {origin slots facts} (h : agrees origin slots facts) (op : RowOp)
    (known : op.readKnown facts) (view : View) :
    step false origin view slots op = step true origin view slots op := by
  cases op with
  | copy | binary => rfl
  | read dst i offset layout failure =>
    funext j
    simp [step,value,h i offset known]

/-- Operations are recorded in reverse order while following the checked CFG. -/
private def run (fixed : Bool) (origin : UInt64) (view : View) : List RowOp → Words → Words
  | [], slots => slots
  | op :: prior, slots => step fixed origin view (run fixed origin view prior slots) op

private theorem trace_correct (trace : AddressTrace cursor ops facts) (slots : Words) (view : View) :
    agrees (slots cursor) (run false (slots cursor) view ops slots) facts ∧
    run false (slots cursor) view ops slots = run true (slots cursor) view ops slots := by
  induction trace with
  | start =>
    constructor
    · intro i d found
      by_cases h : cursor = i
      · subst i
        have hd : d = 0 := by simpa [initialOffsets] using found.symm
        simp [run,hd]
      · simp [initialOffsets,Std.HashMap.getElem?_insert,h] at found
    · rfl
  | step prior known ih =>
    obtain ⟨agreement,states⟩ := ih
    constructor
    · exact step_agrees agreement _ view
    · exact (fixed_step agreement _ known view).trans
        (congrArg (fun state => step true (slots cursor) view state _) states)

/-- Fixed-offset field loads from a fitted record and loads through the
    original registers produce the same word state for every immutable view. -/
theorem FittedRow.same_words (row : FittedRow cursor last) (slots : Words) (view : View) :
    run false (slots cursor) view row.ops.reverse slots = run true (slots cursor) view row.ops.reverse slots := by
  obtain ⟨_,trace⟩ := row.traced
  exact (trace_correct trace slots view).2

private theorem same_arg {a b : Words} {args : List Arg}
    (same : ∀ i ∈ RecordReplay.registers args, a i = b i) {x : Arg} (member : x ∈ args) :
    arg a x = arg b x := by
  cases x with
  | lit => rfl
  | reg i => exact same i (List.mem_filterMap.mpr ⟨_,member,rfl⟩)

private theorem fixed_value (op : RowOp) (a b : Words) (origin view)
    (same : ∀ i ∈ op.fixedInputs, a i = b i) :
    value true origin view a op = value true origin view b op := by
  cases op with
  | copy dst x => exact same_arg (args := [x]) same (by simp)
  | binary fn dst x y =>
    change fn.eval (arg a x) (arg a y) = fn.eval (arg b x) (arg b y)
    rw [same_arg (args := [x,y]) same (x := x) (by simp),
        same_arg (args := [x,y]) same (x := y) (by simp)]
  | read => rfl

private theorem select_words (ops : List RowOp) (live : List Nat) (slots : Words) (origin view) :
    ∀ i ∈ live, run true origin view ops slots i =
      run true origin view (RecordReplay.selectWrites RowOp.destination RowOp.fixedInputs live ops) slots i := by
  induction ops generalizing live with
  | nil => simp [RecordReplay.selectWrites]
  | cons op rest ih =>
    intro i member
    by_cases keep : op.destination ∈ live
    · simp only [RecordReplay.selectWrites,if_pos keep,run,step]
      by_cases dest : i = op.destination
      · simp only [if_pos dest]
        apply fixed_value
        intro j input
        exact ih _ j (RecordReplay.mem_beforeWrite.mpr (Or.inl input))
      · simp only [if_neg dest]
        exact ih _ i (RecordReplay.mem_beforeWrite.mpr (Or.inr ⟨member,dest⟩))
    · have dest : i ≠ op.destination := fun eq => keep (eq ▸ member)
      simpa [RecordReplay.selectWrites,keep,run,step,dest] using ih live i member

private theorem outside_words (ops : List RowOp) (slots : Words) (origin view i)
    (outside : i ∉ ops.map RowOp.destination) : run true origin view ops slots i = slots i := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at outside
    simpa [run,step,outside.1] using ih outside.2

/-- A last-row return observes the same words after executing just the
    operations that provide its operands. -/
theorem FittedRow.observed_words (row : FittedRow cursor last) (live : List Nat) (slots : Words) (view : View) :
    ∀ i ∈ live, run false (slots cursor) view row.ops.reverse slots i =
      run true (slots cursor) view (row.forWords live).reverse slots i := by
  rw [row.same_words]
  simpa [FittedRow.forWords] using select_words row.ops.reverse live slots (slots cursor) view

/-- Dead writes are removed only from a fitted copy. Every word, including
    scratch state observed on a later partial row, matches the original. -/
theorem FittedRow.live_words (row : FittedRow cursor last) (slots : Words) (view : View) :
    run false (slots cursor) view row.ops.reverse slots =
      run true (slots cursor) view row.liveOps.reverse slots := by
  rw [row.same_words]
  let live := row.ops.map RowOp.destination
  let kept := RecordReplay.selectWrites RowOp.destination RowOp.fixedInputs live row.ops.reverse
  have eqOps : row.liveOps.reverse = kept := by simp [FittedRow.liveOps,FittedRow.forWords,kept,live]
  rw [eqOps]
  funext i
  by_cases used : i ∈ live
  · exact select_words row.ops.reverse live slots _ view i used
  · have outside : i ∉ row.ops.reverse.map RowOp.destination := by simpa [live,List.map_reverse] using used
    have subset := RecordReplay.selectWrites_sublist RowOp.destination RowOp.fixedInputs live row.ops.reverse
    rw [outside_words _ _ _ _ _ outside, outside_words _ _ _ _ _ (fun h => outside ((subset.map _).subset h))]

end Vive.Values.RecordValidation
