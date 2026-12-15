-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ScalarInputs.Rules
import Vive.Core.IR.Operands.Fold
import Vive.Core.Check.Names

/-! Relate the native scalar input plan to the per-formal rule. -/
namespace Vive.Core.ScalarInputs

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

open FormalPlan (Rows clearWritten)
open FormalPlan.Rows (Ready drop disabled)

theorem permits_call (has : Formal → Bool) :
    permitsWith keep has i (.step (.call name ts args windows) yes no) ↔
    ∀ j, args[j]? = some i → has (name,j) ∧ windows.any (·.position == j) = false := by
  simp [permitsWith,Analysis.Indexed.all,List.all_eq_true,Prod.forall,
    List.mk_mem_zipIdx_iff_getElem?,Decidable.or_iff_not_imp_left]
  exact ⟨fun h j hit => h i j hit rfl,fun h _ j hit eq => h j (eq ▸ hit)⟩

/-- A step keeps a ready input exactly when its per-slot check succeeds. -/
theorem retainWords_ready (xs : Rows) (op : Instr) (has : Formal → Bool) :
    Ready (has ·) (retainWords d xs op) i ↔
    Ready (has ·) xs i ∧ permitsWith (formalKeeps d) has i op := by
  unfold retainWords retain
  split
  · simp only [Analysis.withMembers,Rows.forwarded,permits_call]
    simp [List.any_eq_false]
  · rename_i cmd y n
    by_cases held : bankKeeps d cmd i <;> simp [permitsWith,formalKeeps,Ready,held]
  · rename_i op yes no call_ other
    rw [permitsWith.eq_2 _ _ _ _ _ _ call_]
    simp only [formalKeeps,other,primitiveKeeps_eq]
    cases clobbers true op with
    | none => simp [Ready]
    | some ds => simp [clearWritten,drop]
  · rw [permitsWith.eq_3] <;> first | assumption | simp

private theorem step (xs : Rows) (op : Instr) (has : Formal → Bool) :
    Ready (has ·) (wordStep d xs op) i ↔
      Ready (has ·) xs i ∧ (addressed? op ≠ some i ∧ permitsWith (formalKeeps d) has i op) := by
  unfold wordStep
  cases addressed? op <;> simp [disabled,retainWords_ready,ne_comm,and_comm,and_left_comm,and_assoc]

private theorem empty {xs : Rows} (no : xs.all Option.isNone) : ¬Ready p xs i := by
  rintro ⟨vs,hit,_⟩
  cases Array.all_eq_true'.mp no _ (Array.mem_of_getElem? hit)

/-- Each rule collects exactly the prerequisites of the per-slot check
    and excludes inputs whose address is needed. -/
theorem conditions (q : CheckedProc) (has : Formal → Bool) (i : Nat) :
    (∃ vs, (i,vs) ∈ wordRules q ∧ ∀ k ∈ vs, has k) ↔
    (Ready (has ·) (initial q) i ∧ ∀ ins ∈ q.code.toList, addressed? ins ≠ some i) ∧
      ∀ ins ∈ q.code.toList, permitsWith (formalKeeps q.decl) has i ins := by
  unfold wordRules
  dsimp only
  split
  · rename_i no
    simp [empty no]
  · rw [Rows.listed,←Array.foldl_toList,Rows.process (wordStep q.decl)
      (fun op => addressed? op ≠ some i ∧ permitsWith (formalKeeps q.decl) has i op)
      (fun xs ins => step xs ins has)]
    simp only [forall_and,and_assoc]

/-- With distinct names, the worker found for each slot supplied its rule. -/
private theorem unique_valid (p : Checked) (names : (p.procs.map (·.decl.name)).Nodup) :
    let rules := p.procs.map fun q => (q.decl.name,wordRules q)
    let plan := FormalPlan.solve rules
    let xs := planFormals plan
    xs.all (validates p xs) := by
  intro rules plan xs
  rcases FormalPlan.closed rules with empty | fixed
  · simp [xs,plan,empty,planFormals]
  apply List.all_eq_true.mpr
  rintro ⟨name,i⟩ selected
  change (name,i) ∈ planFormals (FormalPlan.solve rules) at selected
  rw [←fixed] at selected
  simp [planFormals,FormalPlan.prune,rules,List.flatMap_map,List.map_map,
    FormalPlan.accepted,FormalPlan.index_lookup,List.all_eq_true] at selected
  obtain ⟨q,mem,⟨needs,rule,covered⟩,rfl⟩ := selected
  have known : ∀ k ∈ needs, xs.contains k := by
    rintro ⟨callee,pos⟩ child
    have chosen := covered callee pos child
    change (plan.lookup callee).any (pos ∈ ·) = true at chosen
    cases hit : plan.lookup callee <;> simp [hit] at chosen
    obtain ⟨left,right,row,_⟩ := List.lookup_eq_some_iff.mp hit
    simp [xs,planFormals,row,chosen]
  obtain ⟨⟨ready,_⟩,code⟩ := (conditions q xs.contains i).mp ⟨needs,rule,known⟩
  have allowed : eligible q i := by
    cases ok : eligible q i
    · simp [Ready,initial,inputRows,withAllowedSlots_eq,ok] at ready
    · rfl
  have found : p.findProc? q.decl.name = some q := findDecl?_named names mem
  simpa only [validates,validatesWith,found,Option.any_some,allowed,Bool.true_and,permits,
    ←Array.all_toList,List.all_eq_true] using code

theorem checkedPlan (p : Checked) :
    let plan := FormalPlan.solve (p.procs.map fun proc => (proc.decl.name,wordRules proc))
    buildPlan p = if (planFormals plan).all (validates p (planFormals plan)) then plan else [] := by
  unfold buildPlan
  dsimp only
  split
  · rename_i skip
    rcases Bool.or_eq_true_iff.mp skip with empty | unique
    · simp [List.isEmpty_iff.mp empty,planFormals]
    · rw [if_pos (unique_valid p ((allDistinct_iff _).mp unique))]
  · rfl

theorem buildPlan_closed (p : Checked) :
    (planFormals (buildPlan p)).all (validates p (planFormals (buildPlan p))) = true := by
  rw [checkedPlan]
  split
  · assumption
  · rfl

theorem approved {p : Checked} {fs : List Formal} (closed : fs.all (validates p fs))
    (member : (n,i) ∈ fs) (found : p.procs.find? (·.decl.name == n) = some q) :
    eligible q i ∧ q.code.all (permits q.decl fs i) := by
  simpa [validates,validatesWith,found] using List.all_eq_true.mp closed (n,i) member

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
