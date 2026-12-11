-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Optimize.EffectSummary
import Vive.Core.Difference.Reference
import Vive.Core.Optimize.Elision.Provider
import Vive.Core.ByteInputsProof
import Std.Data.TreeMap.Lemmas

namespace Vive.Core.ReturnBounds
open Reference

def Fact.holds (f : Fact) (s : Slots) : Prop :=
  ∀ v n, readArg s (.reg f.index) = .ok v → readLength s f.view = .ok n → v.toNat + f.width ≤ n

def Valid (row : Row) (s : Slots) : Prop := ∀ f ∈ row, f.holds s

theorem proves_sound (valid : Valid row s) (hit : proves row f = true) : f.holds s := by
  obtain ⟨g,mem,strong⟩ := List.any_eq_true.mp hit
  simp only [Fact.stronger,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at strong
  intro v n read len
  have h := valid g mem v n (by rwa [strong.1.2]) (by rwa [strong.1.1])
  omega

theorem Proofs.returned_checked (d : Proofs p calls inputs) (member : f ∈ d.returned b pairs) :
    d.accepts b f = true := by
  unfold returned at member
  dsimp only at member
  split at member
  · contradiction
  · obtain ⟨g,_,found⟩ := List.mem_filterMap.mp member
    simp only [guard, bind, Option.bind, pure, Option.pure_def] at found
    split at found <;> try contradiction
    rename_i live
    split at found <;> try contradiction
    rename_i one
    cases found
    unfold accepts
    apply Bool.and_eq_true_iff.mpr
    split at live <;> try contradiction
    rename_i ok
    split at one <;> try contradiction
    rename_i fit
    refine ⟨ok,?_⟩
    let fits := fun width => (exits p b).all fun pc => d.atPC pc {g with width}
    change fits (([8,6,4,3,2].find? fits).getD 1) = true
    cases width : [8,6,4,3,2].find? fits with
    | none => exact fit
    | some k => exact List.find?_some width

/-- With no incoming promises, a successful refutation preserves the
    result of every possible local search, including a more precise one. -/
theorem noLocalBounds_empty (skip : noLocalBounds p (exits p true) (exits p false))
    (plan : GapPlan.Plan p) (ok : Bool) (pairs : List Fact) :
    (⟨plan,none⟩ : Proofs p calls inputs).returned ok pairs = [] := by
  let reaches := fun (pcs : List Nat) (m : GapPlan.Model) => pcs.any (fun pc => (m.reached p)[pc]? == some true)
  have excluded : (exits p ok).isEmpty || reaches (exits p ok) (emptyViews p) ||
      reaches (exits p ok) (equalIndices p) := by
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp skip
    cases ok <;> assumption
  unfold Proofs.returned
  dsimp only
  split
  · rfl
  · rename_i nonempty
    apply List.filterMap_eq_nil_iff.mpr
    intro f _
    by_cases live : f.atExit p.decl ok = true
    · have arg : f.index < p.decl.args.length := by
        by_cases inside : f.index < p.decl.args.length
        · exact inside
        · simp [Fact.atExit,getElem?_neg p.decl.args f.index inside] at live
      have miss : ¬(exits p ok).all (fun pc => (⟨plan,none⟩ : Proofs p calls inputs).atPC pc {f with width := 1}) := by
        intro found
        have impossible (m : GapPlan.Model) (reached : reaches (exits p ok) m) (large : m.extent f.view ≤ m.word f.index) :
            False := by
          obtain ⟨pc,member,at_⟩ := List.any_eq_true.mp reached
          have hit := List.all_eq_true.mp found pc member
          simp only [Proofs.atPC,Option.any_none,Bool.or_false,Fact.demand,GapPlan.Plan.proves,GapPlan.Demand.indexed] at hit
          have fit : m.word f.index + 1 ≤ m.extent f.view := plan.gap_in_model m (beq_iff_eq.mp at_) hit
          omega
        rcases Bool.or_eq_true_iff.mp excluded with empty | equal
        · rcases Bool.or_eq_true_iff.mp empty with no | reached
          · contradiction
          · exact impossible (emptyViews p) reached (Nat.zero_le _)
        · exact impossible (equalIndices p) equal (by simp [equalIndices,GapPlan.Model.withLength,arg])
      simp [guard,live,miss]
    · simp [guard,live]

theorem infer_checked (issued : infer p calls inputs = some row) :
    ∃ d : Proofs p calls inputs, ∀ b f, f ∈ row.atExit b → d.accepts b f = true := by
  unfold infer at issued
  simp only [guard, bind, Option.bind, pure, Option.pure_def] at issued
  repeat' first | split at issued <;> try contradiction
  all_goals
    cases issued
    apply Exists.intro
    intro b f member
    cases b <;> exact Proofs.returned_checked _ member

private theorem at_return (d : Proofs p calls inputs)
    (accepted : d.accepts ok f = true) (done : p.code[pc]? = some (.ret ok)) : d.atPC pc f = true := by
  obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp done
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2 pc (by simp [exits,inside,done])

private theorem local_sound {f : Fact} (plan : GapPlan.Plan proc) (h : Analysis.Visit (RawStep proc policy) start pc s)
    (hit : plan.proves (f.demand pc) = true) : f.holds s := by
  have bound := plan.gap_on_visit h hit
  intro v n read len
  simpa [Fact.demand,GapPlan.Demand.indexed,GapPlan.values,GapPlan.extent,Range.seen read,len,Except.toOption] using bound

private theorem retained_sound (kept : ∀ i, i ∉ writes → t[i]? = s[i]?)
    (valid : Valid row s) : Valid (retained row writes) t := by
  intro f member v n read len
  obtain ⟨mem,unchanged⟩ := List.mem_filter.mp member
  simp [List.contains_iff_mem] at unchanged
  exact valid f mem v n (by simpa [readArg,liveAt,kept _ unchanged.2] using read)
    (by simpa [readLength,liveAt,kept _ unchanged.1] using len)

private theorem copy_sound (raw : runOp policy s m (.set dst (.reg src)) = .ok out)
    (valid : Valid row s) : Valid (copy row dst src) out.slots := by
  obtain ⟨v,read,done⟩ := Result.bind_ok raw
  cases done
  intro f member
  rcases List.mem_append.mp member with left|right
  · obtain ⟨g,mem,found⟩ := List.mem_filterMap.mp left
    split at found <;> try contradiction
    rename_i match_
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at match_
    cases found
    intro w n result length
    have original : readLength s g.view = .ok n := by
      simpa [readLength,liveAt,Array.set!_eq_setIfInBounds, Ne.symm match_.2] using length
    have bound := valid g mem v n (by rwa [match_.1]) original
    have le := Range.set_word_le (s := s) dst v
    rw [Range.seen result] at le
    change w.toNat + g.width ≤ n
    omega
  · exact retained_sound (Range.set_other dst _) valid f right

private theorem found_inside (raw : runOp policy s m (.octetFind d v j reverse) = .ok out)
    (hit : out.ok = true) (apart : d ≠ v) : (Fact.mk v d 1).holds out.slots := by
  obtain ⟨view,get,more⟩ := Result.bind_ok raw
  cases view <;> try cases more
  case slice cells first stop =>
    obtain ⟨byte,readByte,done⟩ := Result.bind_ok more
    cases byte <;> try cases done
    case octet needle =>
      cases result : octetSearchIndex cells first stop needle reverse with
      | none =>
        simp [result,pure,Except.pure] at done
        cases done; cases hit
      | some i =>
        simp [result,pure,Except.pure] at done
        cases done
        intro w n read len
        have original : readLength s v = .ok n := by
          simpa [readLength,liveAt,Array.set!_eq_setIfInBounds,apart] using len
        simp [readLength,get,bind,Except.bind,pure,Except.pure] at original
        have inside := (octetSearch_hit result).1
        have le := Range.set_word_le (s := s) d i.toUInt64
        rw [Array.set!_eq_setIfInBounds] at le
        change readArg (s.setIfInBounds d (some (.word i.toUInt64))) (.reg d) = .ok w at read
        rw [Range.seen read] at le
        have narrow : i.toUInt64.toNat ≤ i := Nat.mod_le ..
        change w.toNat + 1 ≤ n
        omega

private theorem primitive (raw : runOp policy s m op = .ok out)
    (valid : Valid row s) : Valid (step calls inputs row op out.ok) out.slots := by
  unfold step
  split
  · exact copy_sound raw valid
  · rename_i d v needle reverse
    have kept := retained_sound (Range.reference_writes raw (show Range.writtenSlots out.ok _ = some [d] from rfl)) valid
    split
    · rename_i hit
      intro f mem
      rcases List.mem_cons.mp mem with rfl|prior
      · obtain ⟨ok,apart⟩ := Bool.and_eq_true_iff.mp hit
        exact found_inside raw ok (bne_iff_ne.mp apart)
      · exact kept _ prior
    · exact kept
  · cases raw
  · cases known : Range.writtenSlots out.ok op with
    | none => exact fun _ h => by cases h
    | some slots => exact retained_sound (Range.reference_writes raw known) valid

theorem actual_slot (hit : actual? args j = some i) (saved returned : Slots)
    (live : (restoreArgs saved args returned)[i]?.join = some v) : returned[j]?.join = some v := by
  simp only [actual?,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some,Option.some.injEq] at hit
  obtain ⟨a,found,_,last,rfl⟩ := hit
  have outside : a ∉ args.drop (j+1) := by
    intro h
    simp [guard,List.contains_iff_mem,h] at last
  obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp found
  have cut : args.take j ++ a :: args.drop (j+1) = args := by
    rw [← eq,← List.drop_eq_getElem_cons inside,List.take_append_drop]
  have bound : a < saved.size := by
    by_cases h : a < saved.size
    · exact h
    have missing : (restoreArgs saved args returned).size ≤ a := by simpa [restoreArgs_size] using Nat.le_of_not_gt h
    rw [Array.getElem?_eq_none missing] at live
    contradiction
  have assigned := Range.restore_last_actual saved returned (args.take j) (args.drop (j+1)) a bound outside
  rw [cut,List.length_take,Nat.min_eq_left (Nat.le_of_lt inside),CallInventory.value_eq_join] at assigned
  simpa [assigned] using live

private theorem actual_live (hit : actual? args j = some i) (saved returned : Slots)
    (live : liveAt (restoreArgs saved args returned) i = .ok v) : liveAt returned j = .ok v := by
  unfold liveAt at live
  split at live <;> try contradiction
  rename_i w present
  cases live
  rw [liveAt,actual_slot hit saved returned present]

theorem Fact.map_sound (f : Fact) (mapped : f.map? args = some output) (good : f.holds returned) :
    output.holds (restoreArgs saved args returned) := by
  simp only [map?,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some,Option.some.injEq] at mapped
  obtain ⟨view,v,index,i,rfl⟩ := mapped
  intro w n read len
  obtain ⟨_,iw,r⟩ := Result.bind_ok read
  obtain ⟨_,vw,l⟩ := Result.bind_ok len
  apply good w n
  · simpa [readArg,actual_live i _ _ iw,bind,Except.bind] using r
  · simpa [readLength,actual_live v _ _ vw,bind,Except.bind] using l

/-- A retained formal in this index analysis must have one of the existing
    input certificates. Neither permits guessing from the callee's name. -/
private def LocalInputs (p : Checked) (inputs : InputPlan) : Prop :=
  ∀ name j, j ∈ inputs.getD name [] →
    ByteInputs.contains (ByteInputs.build p) name j = true ∨
    (name,j) ∈ ScalarInputs.planFormals (ScalarInputs.buildPlan p)

/-- For Core bodies without opaque workers or shared references, the
    concrete input plan discharges the retention premise itself. -/
private theorem local_inputs (p : Checked) (local_ : ∀ q ∈ p.procs, q.decl.nativeLeaf = none ∧
    ∀ a ∈ q.decl.args, a.sharedReferenceInput = false) : LocalInputs p (InputPlan.analyze p) := by
  have descriptors : LocalInputs p (ByteInputs.index (ByteInputs.build p)) := by
    intro n i member
    rw [Std.HashMap.getD_eq_getD_getElem?,FormalPlan.index_lookup] at member
    cases h : (ByteInputs.build p).lookup n with
    | none => simp [h] at member
    | some slots => exact .inl (by simpa [ByteInputs.contains,h,List.contains_iff_mem] using member)
  have words : ∀ (rows : FormalPlan.Plan) (plan : InputPlan), (∀ row ∈ rows, row ∈ ScalarInputs.buildPlan p) →
      LocalInputs p plan → LocalInputs p (rows.foldl InputPlan.more plan) := by
    intro rows
    induction rows with
    | nil => exact fun _ _ h => h
    | cons head rest ih =>
      intro plan subset ok
      apply ih _ (fun row h => subset row (.tail _ h))
      obtain ⟨name,slots⟩ := head
      simp only [InputPlan.more]
      split
      · exact ok
      · intro n i member
        rw [Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert] at member
        split at member
        · rename_i same
          have eq := beq_iff_eq.mp same
          subst n
          rcases List.mem_append.mp member with new | old
          · exact .inr (List.mem_flatMap.mpr ⟨(name,slots),subset _ (by simp),List.mem_map.mpr ⟨i,new,rfl⟩⟩)
          · exact ok _ _ old
        · exact ok n i (by rwa [Std.HashMap.getD_eq_getD_getElem?])
  have boundary : ∀ (qs : List CheckedProc) (plan : InputPlan),
      (∀ q ∈ qs, q ∈ p.procs) → qs.foldl InputPlan.boundary plan = plan := by
    intro qs
    induction qs with
    | nil => exact fun _ _ => rfl
    | cons q qs ih =>
      intro plan subset
      obtain ⟨native,refs⟩ := local_ q (subset q (by simp))
      have empty : (q.decl.args.zipIdx.filterMap fun (s,i) => if s.sharedReferenceInput then some i else none) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i mem
        obtain ⟨⟨s,j⟩,pair,used⟩ := List.mem_filterMap.mp mem
        simp [refs s (List.fst_mem_of_mem_zipIdx pair)] at used
      rw [List.foldl_cons,ih _ (fun r h => subset r (.tail _ h))]
      simp [InputPlan.boundary,native,empty,InputPlan.more]
  unfold InputPlan.analyze
  rw [boundary _ _ (fun _ h => h)]
  exact words _ _ (fun _ h => h) descriptors

/-- An input certificate establishes retention at every visited instruction
    of the selected body, including visits made before a refusal. -/
structure InputEvidence (p : Checked) (inputs : InputPlan) : Prop where
  holds : ∀ {policy name i proc start pc s}, i ∈ inputs.getD name [] →
    p.procs.find? (·.decl.name == name) = some proc → History p policy proc start pc s → s[i]? = start[i]?

theorem source_inputs (p : Checked) (local_ : ∀ q ∈ p.procs, q.decl.nativeLeaf = none ∧
    ∀ a ∈ q.decl.args, a.sharedReferenceInput = false) : InputEvidence p (InputPlan.analyze p) := by
  constructor
  intro policy name i q start pc s kept found path
  rcases local_inputs p local_ name i kept with view | word
  · have named := beq_iff_eq.mp (List.find?_some (p := fun q : CheckedProc => q.decl.name == name) found)
    subst name
    exact ByteInputs.preserves_slot view found path
  · exact ScalarInputs.planFormal_slot found word path

theorem retained_call (evidence : InputEvidence prog inputs)
    (prepared : prepareCall s args ws = .ok (some (values,parents)))
    (found : prog.procs.find? (·.decl.name == name) = some q)
    (child : History prog policy q (entrySlots q values) ret returned)
    (outside : i ∉ inputs.writes name args) :
    (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? := by
  apply Range.restore_preserves_slot
  intro j pair
  have kept := InputPlan.outside outside pair
  exact restore_formal prepared (List.mem_zipIdx_iff_getElem?.mp pair) (evidence.holds kept found child)

def Includes (sup sub : Calls) : Prop := ∀ name b f, f ∈ sub name b → f ∈ sup name b

/-- Relate each published claim to the check on the chosen definition.
    A recursive call may use fewer hypotheses than its callers. -/
def Issued (prog : Checked) (calls : Calls) (inputs : InputPlan) : Prop :=
  ∀ name q, prog.procs.find? (·.decl.name == name) = some q → 0 < q.code.size →
    ∀ b f, f ∈ calls name b →
      ∃ deps, Includes calls deps ∧ ∃ d : Proofs q deps inputs, d.accepts b f = true

private theorem added (imports : CheckedProc → Option Summary) (deps rows : Index)
    (name : String) (b : Bool) :
    (Index.add imports inputs deps rows p).lookup name b = rows.lookup name b ∨
    (p.decl.name = name ∧ rows.lookup name b = [] ∧ (imports p = none →
      (Index.add imports inputs deps rows p).lookup name b =
        (infer p deps.lookup inputs).elim [] (·.atExit b))) := by
  unfold Index.add
  split
  · exact .inl rfl
  · unfold Index.lookup
    rw [Std.TreeMap.getElem?_insertIfNew]
    split
    · rename_i fresh
      have same := Std.compare_eq_iff_eq.mp fresh.1
      subst name
      rw [Std.TreeMap.getElem?_eq_none fresh.2]
      apply Or.inr
      refine ⟨rfl,rfl,fun source => ?_⟩
      change ((imports p).orElse fun _ => infer p deps.lookup inputs).elim [] _ = _
      rw [source]; rfl
    · exact .inl rfl

private theorem extend (imports : CheckedProc → Option Summary) (deps rows : Index)
    (source : 0 < p.code.size → imports p = none) (current : prog.procs.find? (·.decl.name == p.decl.name) = some p)
    (prior : Includes rows.lookup deps.lookup) (issued : Issued prog rows.lookup inputs) :
    let out := Index.add imports inputs deps rows p
    Includes out.lookup deps.lookup ∧ Issued prog out.lookup inputs := by
  let out := Index.add imports inputs deps rows p
  have keeps : Includes out.lookup rows.lookup := by
    intro n b f old
    rcases added (inputs := inputs) (p := p) imports deps rows n b with same | ⟨_,empty,_⟩
    · simpa [out,same] using old
    · simp [empty] at old
  have covered : Includes out.lookup deps.lookup := fun n b f h => keeps n b f (prior n b f h)
  refine ⟨covered,?_⟩
  intro name q found body b f mem
  rcases added (inputs := inputs) (p := p) imports deps rows name b with same | ⟨rfl,_,added⟩
  · rw [same] at mem
    obtain ⟨inner,sub,cert⟩ := issued name q found body b f mem
    exact ⟨inner,fun n b f h => keeps n b f (sub n b f h),cert⟩
  · cases Option.some.inj (found.symm.trans current)
    rw [added (source body)] at mem
    cases res : infer p deps.lookup inputs with
    | none => simp [res] at mem
    | some s =>
      obtain ⟨check,h⟩ := infer_checked res
      exact ⟨deps.lookup,covered,check,h b f (by simpa [res] using mem)⟩

/-- For a source graph, every fact in the executable index comes from
    checking the selected definition. The component order affects discovery,
    but safety does not require a particular order or absence of cycles. -/
theorem Index.source_issued (order : List (List CheckedProc)) (imports : CheckedProc → Option Summary)
    (sources : ∀ batch ∈ order, ∀ p ∈ batch,
      (0 < p.code.size → imports p = none) ∧ prog.procs.find? (·.decl.name == p.decl.name) = some p) :
    Issued prog (Index.assemble order imports inputs).lookup inputs := by
  let present := fun p => (0 < p.code.size → imports p = none) ∧ prog.procs.find? (·.decl.name == p.decl.name) = some p
  let run := fun (deps : Index) (batch : List CheckedProc) => batch.foldl (Index.add imports inputs deps) deps
  have one : ∀ (batch : List CheckedProc) (deps rows : Index), (∀ p ∈ batch, present p) →
      Includes rows.lookup deps.lookup → Issued prog rows.lookup inputs →
      Issued prog (batch.foldl (Index.add imports inputs deps) rows).lookup inputs := by
    intro batch
    induction batch with
    | nil => exact fun _ _ _ _ h => h
    | cons p ps ih =>
      intro deps rows all sub ok
      obtain ⟨src,found⟩ := all p (by simp)
      obtain ⟨sub,ok⟩ := extend imports deps rows src found sub ok
      exact ih _ _ (fun q h => all q (.tail _ h)) sub ok
  have assemble : ∀ (batches : List (List CheckedProc)) (idx : Index),
      (∀ batch ∈ batches, ∀ p ∈ batch, present p) → Issued prog idx.lookup inputs →
      Issued prog (batches.foldl run idx).lookup inputs := by
    intro batches
    induction batches with
    | nil => exact fun _ _ h => h
    | cons batch batches ih =>
      intro rows all issued
      exact ih _ (fun qs h => all qs (.tail _ h))
        (one batch rows rows (all batch (by simp)) (fun _ _ _ h => h) issued)
  apply assemble order {} sources
  intro name q found body b f mem
  simp [Index.lookup] at mem

private def Transition (p : CheckedProc) (calls : Calls) (inputs : InputPlan)
    (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) : Prop :=
  ∀ f, Valid f s → ∃ out, (dst,out) ∈ transfer p calls inputs pc f ∧ Valid out t

private theorem after_visit (c : Certificate p calls inputs)
    (walk : Analysis.Visit (Transition p calls inputs) start pc s) :
    Valid (c.atPC pc) s := by
  let meaning := fun (_ : Nat) row s => Valid row s
  obtain ⟨row,loc,good⟩ := Analysis.closedBy_facts_at_visit (meaning := meaning) c.closed
    (fun _ h => by cases h)
    (fun check valid f h => proves_sound valid (List.all_eq_true.mp check _ h))
    (fun valid edge => edge _ valid) walk
  change c.table[pc]?.join = some row at loc
  simpa only [Certificate.atPC,loc,Option.getD_some] using good

private theorem return_sound (d : Proofs proc calls inputs) (h : Analysis.Visit (RawStep proc policy) start pc s)
    (walk : Analysis.Visit (Transition proc calls inputs) start pc s)
    (accepted : d.accepts ok f = true) (done : proc.code[pc]? = some (.ret ok)) : f.holds s := by
  rcases Bool.or_eq_true_iff.mp (at_return d accepted done) with local_ | forwarded
  · exact local_sound d.localGaps h local_
  · cases src : d.incoming with
    | none => simp [src] at forwarded
    | some c => exact proves_sound (after_visit c walk) (by simpa [src] using forwarded)

private theorem step_mem (ins : p.code[pc]? = some (.step op yes no)) :
    (if ok then yes else no, step calls inputs row op ok) ∈ transfer p calls inputs pc row := by
  cases ok <;> simp [transfer,ins]

private theorem returned_step (site : proc.code[pc]? = some (.step (.call name ts args ws) yes no))
    (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (granted : Valid (calls name ok) returned)
    (preserved : ∀ i, i ∉ inputs.writes name args →
       (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]?) :
    Transition proc calls inputs pc s (if ok then yes else no)
      (restoreArgs (moveArgs s args) args (restoreParents parents returned)) := by
  intro row valid
  refine ⟨_,step_mem site,?_⟩
  intro f mem
  rcases List.mem_append.mp mem with passed|old
  · split at passed <;> try contradiction
    rename_i plain
    have windows : ws = [] := by simpa using (Bool.and_eq_true_iff.mp plain).2
    subst ws
    rw [prepare_empty] at prepared
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj prepared))
    obtain ⟨promise,hit,map⟩ := List.mem_filterMap.mp passed
    exact Fact.map_sound promise map (granted _ hit)
  · exact retained_sound preserved valid f (List.mem_filter.mp old).1

private theorem replay (published : Issued prog calls inputs) (evidence : InputEvidence prog inputs)
    (h : History prog policy proc start pc s) :
    ∀ deps, Includes calls deps → Analysis.Visit (Transition proc deps inputs) start pc s := by
  induction h with
  | entry => exact fun _ _ => .entry
  | jump _ ins prior =>
      intro deps subset
      exact .next (prior deps subset) fun row valid => ⟨row,by simp [transfer,ins],valid⟩
  | op _ ins raw prior =>
      intro deps subset
      exact .next (prior deps subset) fun _ valid => ⟨_,step_mem ins,primitive raw valid⟩
  | windowRefused _ ins _ prior =>
      intro deps subset
      apply Analysis.Visit.next (prior deps subset)
      intro row valid
      refine ⟨_,step_mem (ok := false) ins,?_⟩
      simp only [step,List.isEmpty_cons,Bool.and_false,Bool.false_eq_true,if_false,List.nil_append]
      exact fun _ mem => retained_sound (fun _ _ => rfl) valid _ (List.mem_filter.mp mem).1
  | @call proc start pc s name ts args ws yes no values parents callee ret returned ok
      _ ins prepared found history exitAt prior child =>
      intro deps subset
      apply Analysis.Visit.next (prior deps subset)
      apply returned_step ins prepared _ (fun i => retained_call (i := i) evidence prepared found history)
      intro promise hit
      have live : 0 < callee.code.size := by have := (Array.getElem?_eq_some_iff.mp exitAt).1; omega
      obtain ⟨inner,covered,proof,checked⟩ := published name callee found live ok promise (subset name ok promise hit)
      exact return_sound proof history.toRaw (child inner covered) checked exitAt

theorem Certificate.in_bounds (c : Certificate p calls inputs) (published : Issued prog calls inputs)
    (evidence : InputEvidence prog inputs) (h : History prog policy p start pc s)
    (hit : c.admits pc a = true) (index : readArg s a.index = .ok v) (extent : readLength s a.owner = .ok n) :
    v.toNat + a.width ≤ n := by
  have walk := replay published evidence h calls (fun _ _ _ h => h)
  cases idx : a.index with
  | lit l => simp [admits,idx] at hit
  | reg i =>
    simp only [admits,idx] at hit
    exact proves_sound (after_visit c walk) hit _ _ (by rwa [idx] at index) extent

/-- Only a reached provider return must retain the listed inputs and
    establish the selected worker's guarantees for that particular exit. -/
def Supply (inputs : InputPlan) (calls : Calls) : Provider.Supply := fun d args ok out =>
  inputs.Retained d args out ∧ Valid (calls d.name ok) out

private theorem replay_provider (published : Issued prog calls inputs) (evidence : InputPlan.Held prog inputs (Supply inputs calls))
    (h : Provider.History prog policy (Supply inputs calls) proc start pc s) :
    ∀ deps, Includes calls deps → Analysis.Visit (Transition proc deps inputs) start pc s := by
  induction h with
  | entry => exact fun _ _ => .entry
  | jump _ ins prior =>
      intro deps subset
      exact .next (prior deps subset) fun row valid => ⟨row,by simp [transfer,ins],valid⟩
  | op _ ins raw prior =>
      intro deps subset
      exact .next (prior deps subset) fun _ valid => ⟨_,step_mem ins,primitive raw valid⟩
  | windowRefused _ ins _ prior =>
      intro deps subset
      apply Analysis.Visit.next (prior deps subset)
      intro row valid
      refine ⟨_,step_mem (ok := false) ins,?_⟩
      simp only [step,List.isEmpty_cons,Bool.and_false,Bool.false_eq_true,if_false,List.nil_append]
      exact fun _ mem => retained_sound (fun _ _ => rfl) valid _ (List.mem_filter.mp mem).1
  | @call proc start pc s name ts args ws yes no values parents callee ret returned ok
      _ ins prepared found history exitAt prior child =>
      intro deps subset
      apply Analysis.Visit.next (prior deps subset)
      apply returned_step ins prepared _ (fun i => evidence.call (i := i) prepared found history)
      intro promise hit
      have live : 0 < callee.code.size := by have := (Array.getElem?_eq_some_iff.mp exitAt).1; omega
      obtain ⟨inner,covered,proof,checked⟩ := published name callee found live ok promise (subset name ok promise hit)
      exact return_sound proof history.toRaw (child inner covered) checked exitAt

  | @denied _ _ _ _ op _ _ _ site reason prior =>
      intro deps subset
      apply Analysis.Visit.next (prior deps subset)
      intro row valid
      refine ⟨_,step_mem (ok := false) site,?_⟩
      cases Provider.mayDeny reason <;> first | exact retained_sound (fun _ _ => rfl) valid | intro _ h; cases h
  | scheduled _ site event prior =>
      intro deps subset
      apply Analysis.Visit.next (prior deps subset)
      intro row _
      refine ⟨_,step_mem site,?_⟩
      cases event <;> intro _ h <;> cases h
  | native _ site prepared found _ grant prior =>
      intro deps subset
      apply Analysis.Visit.next (prior deps subset)
      apply returned_step site prepared _ (fun i => evidence.native (i := i) prepared found grant)
      have named := List.find?_some found
      simp only [beq_iff_eq] at named
      rw [← named]
      exact fun f hit => grant.2 f (subset _ _ f hit)

theorem Certificate.with_provider (c : Certificate p calls inputs) (published : Issued prog calls inputs)
    (evidence : InputPlan.Held prog inputs (Supply inputs calls)) (h : Provider.History prog policy (Supply inputs calls) p start pc s)
    (hit : c.admits pc a = true) (index : readArg s a.index = .ok v) (extent : readLength s a.owner = .ok n) :
    v.toNat + a.width ≤ n := by
  have walk := replay_provider published evidence h calls (fun _ _ _ h => h)
  cases idx : a.index with
  | lit l => simp [admits,idx] at hit
  | reg i =>
    simp only [admits,idx] at hit
    exact proves_sound (after_visit c walk) hit _ _ (by rwa [idx] at index) extent

theorem infer_sound (published : Issued prog calls inputs) (evidence : InputEvidence prog inputs)
    (issued : infer proc calls inputs = some summary) (member : f ∈ summary.atExit ok)
    (done : Machine.exec prog policy fuel (Machine.frame proc args) [] mem = .ok (.returned ok slots,after)) :
    f.holds slots := by
  obtain ⟨pc,h,hit⟩ := history_of_exec done
  obtain ⟨d,check⟩ := infer_checked issued
  exact return_sound d h.toRaw (replay published evidence h calls (fun _ _ _ h => h)) (check ok f member) hit

def ClosedSource (prog : Checked) : Prop :=
  ∀ q ∈ prog.procs, prog.procs.find? (·.decl.name == q.decl.name) = some q ∧
    q.decl.nativeLeaf = none ∧ ∀ a ∈ q.decl.args, a.sharedReferenceInput = false

theorem issued_bodies (source : ∀ q ∈ prog.procs, prog.procs.find? (·.decl.name == q.decl.name) = some q ∧
    (0 < q.code.size → q.decl.nativeLeaf = none)) :
    Issued prog (EffectPlan.build prog inputs context).returned inputs := by
  obtain ⟨order,imports,lookup,selected⟩ := EffectPlan.source_index prog inputs context
    (fun q h => (source q h).2)
  rw [lookup]
  apply Index.source_issued
  intro batch h p q
  obtain ⟨local_,member⟩ := selected batch h p q
  exact ⟨local_,(source p member).1⟩

theorem issued_local (source : ∀ q ∈ prog.procs, prog.procs.find? (·.decl.name == q.decl.name) = some q ∧
    q.decl.nativeLeaf = none) : Issued prog (EffectPlan.build prog inputs context).returned inputs :=
  issued_bodies (fun q h => ⟨(source q h).1,fun _ => (source q h).2⟩)

theorem issued_source (source : ClosedSource prog) :
    Issued prog (EffectPlan.build prog inputs context).returned inputs :=
  issued_local (fun q h => ⟨(source q h).1,(source q h).2.1⟩)

/-- For uniquely named source workers over ordinary frames, this is the
    actual table built by the optimizer. No callee postcondition is assumed. -/
theorem published_source (source : ClosedSource prog) (selected : proc ∈ prog.procs)
    (member : f ∈ (EffectPlan.build prog (InputPlan.analyze prog) context).returned proc.decl.name ok)
    (done : Machine.exec prog policy fuel (Machine.frame proc args) [] mem = .ok (.returned ok slots,after)) :
    f.holds slots := by
  have issued := issued_source (inputs := InputPlan.analyze prog) (context := context) source
  have kept := source_inputs prog (fun q h => (source q h).2)
  obtain ⟨pc,h,hit⟩ := history_of_exec done
  have body : 0 < proc.code.size := by have := (Array.getElem?_eq_some_iff.mp hit).1; omega
  obtain ⟨deps,sub,d,check⟩ := issued proc.decl.name proc (source proc selected).1 body ok f member
  exact return_sound d h.toRaw (replay issued kept h deps sub) check hit

theorem Certificate.source_in_bounds (source : ClosedSource prog)
    (c : Certificate p (EffectPlan.build prog (InputPlan.analyze prog) context).returned (InputPlan.analyze prog))
    (h : History prog policy p start pc s) (hit : c.admits pc a = true)
    (index : readArg s a.index = .ok v) (extent : readLength s a.owner = .ok n) :
    v.toNat + a.width ≤ n :=
  c.in_bounds (issued_source source) (source_inputs prog (fun q m => (source q m).2)) h hit index extent

end Vive.Core.ReturnBounds
