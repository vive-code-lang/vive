-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Checks
import Vive.Core.CallFrame.Outcomes
import Vive.Core.Reference.Provider.History
import Vive.Core.ScalarForwarding

namespace Vive.Core.CallFrame
open Reference

theorem keeps_call_empty : keeps {} i ok (.call name ts args ws) ↔ i ∉ args := by
  constructor
  · intro keep passed
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp passed
    have test := List.all_eq_true.mp keep (i,j) (List.mem_zipIdx_iff_getElem?.mpr at_)
    simp at test
  · intro outside
    apply List.all_eq_true.mpr
    rintro ⟨a,j⟩ member
    have passed : a ∈ args := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
    have ne : a ≠ i := fun same => outside (same ▸ passed)
    simp [ne]

/-- Without a callee preservation plan, the grouped write footprint
    agrees with the individual slot test on both exits. -/
theorem keeps_empty (op : Op) (ok : Bool) (i : Nat) :
    keeps {} i ok op = (ScalarInputs.clobbers ok op).any (fun xs => !xs.contains i) := by
  unfold keeps
  split
  · rename_i name ts args ws
    apply Bool.eq_iff_iff.mpr
    change keeps {} i ok (.call name ts args ws) ↔ (!args.contains i)
    simp [keeps_call_empty]
  · rename_i dst src path
    change (i != dst) = ![dst].contains i
    apply Bool.eq_iff_iff.mpr
    simp
  · rw [ScalarInputs.primitiveKeeps_eq]
    cases op <;> rfl

theorem unpassed (kept : keeps {} i ok (.call name types args ws)) :
    (restoreArgs (moveArgs s args) args out)[i]? = s[i]? :=
  Range.call_other s out args i (keeps_call_empty.mp kept)

private theorem primitive (raw : runOp policy s m op = .ok out)
    (test : (match Range.writtenSlots out.ok op with
      | some changed => !changed.contains i
      | none => ScalarInputs.primitiveKeeps i op) = true) : out.slots[i]? = s[i]? := by
  cases writes : Range.writtenSlots out.ok op with
  | some changed => exact Range.reference_writes raw writes i (by simpa [writes] using test)
  | none => exact ScalarInputs.primitive_keeps raw (by simpa [writes] using test)

theorem primitive_frame (raw : runOp policy s m op = .ok out)
    (kept : keeps plan i out.ok op = true) : out.slots[i]? = s[i]? := by
  cases op <;> try exact primitive raw kept
  case call => cases raw
  case borrow dst src path =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    cases done
    exact Range.set_other dst _ i (by simpa [keeps] using kept)

theorem scheduled_frame (obs : Provider.Observed d op s ok t)
    (kept : keeps plan i ok op = true) : t[i]? = s[i]? := by
  exact ScalarInputs.scheduled_keeps obs (by cases obs <;> first | exact kept | contradiction)

/-- A step can decline unchanged or expose the actual call, including
    its selected exit, window preflight and restored caller slots. -/
inductive Action (p : Checked) (policy : RunPolicy) (grant : Provider.Supply) :
    Op → Slots → Bool → Slots → Prop where
  | primitive (ran : runOp policy before m op = .ok out) (ok : out.ok = tag) : Action p policy grant op before tag out.slots
  | refused (possible : Provider.canRefuse op || (op matches .call _ _ _ (_::_))) :
    Action p policy grant op before false before
  | scheduled (ran : Provider.Observed d op before tag after) : Action p policy grant op before tag after
  | native (prep : prepareCall before xs ws = .ok (some (args,parents)))
    (found : p.findProc? name = some q) (leaf : q.decl.nativeLeaf = some provider)
    (given : grant q.decl args ok returned) :
    Action p policy grant (.call name ts xs ws) before ok (restoreArgs (moveArgs before xs) xs (restoreParents parents returned))
  | call (prep : prepareCall before xs ws = .ok (some (args,parents)))
    (found : p.findProc? name = some q) (run : Provider.History p policy grant q (entrySlots q args) ret returned)
    (exit : q.code[ret]? = some (.ret ok)) :
    Action p policy grant (.call name ts xs ws) before ok (restoreArgs (moveArgs before xs) xs (restoreParents parents returned))

/-- Follow both feasible exits. A kept slot is unchanged on either,
    and a successful step can establish new facts about its outputs. -/
theorem follow (seen : CheckedProc → Slots → Nat → Slots → Prop)
    (entry : ∀ q s, seen q s 0 s)
    (jump : ∀ {q start pc s i}, q.code[pc]? = some (.jump i) → seen q start pc s → seen q start i s)
    (step : ∀ {q start pc s y n t op} (ok : Bool), q.code[pc]? = some (.step op y n) →
      s.size = start.size → seen q start pc s → (ok ∨ canRefuse op) →
      (∀ i, keeps {} i ok op → t[i]? = s[i]?) → Action p policy grant op s ok t →
      seen q start (if ok then y else n) t)
    (run : Provider.History p policy grant q start pc s) : seen q start pc s := by
  induction run with
  | entry => exact entry _ _
  | jump _ site prior => exact jump site prior
  | op past site raw prior =>
    exact step _ site past.frame_size prior (ordinary raw) (fun _ => primitive_frame raw) (.primitive raw rfl)
  | denied past site can prior =>
    exact step false site past.frame_size prior (.inr (denied (Provider.mayDeny can))) (fun _ _ => rfl) (.refused (by simp [can]))
  | windowRefused past site _ prior =>
    exact step false site past.frame_size prior (.inr rfl) (fun _ _ => rfl) (.refused rfl)
  | scheduled past site obs prior =>
    exact step _ site past.frame_size prior (scheduled obs) (fun _ => scheduled_frame obs) (.scheduled obs)
  | call past site prep found body ret prior _ =>
    exact step _ site past.frame_size prior (.inr rfl) (fun _ => unpassed)
      (.call prep (by rwa [Checked.findProc?_eq]) body ret)
  | native past site prep found leaf given prior =>
    exact step _ site past.frame_size prior (.inr rfl) (fun _ => unpassed)
      (.native prep (by rwa [Checked.findProc?_eq]) leaf given)

/-- Intraprocedural call edges expose only facts justified by the plan.
    A failed window preflight also satisfies this frame condition. -/
inductive Step (plan : Plan) (proc : CheckedProc) (policy : RunPolicy) :
    Nat → Slots → Nat → Slots → Prop where
  | jump (atPC : proc.code[pc]? = some (.jump dst)) : Step plan proc policy pc s dst s
  | op (atPC : proc.code[pc]? = some (.step instr yes no))
      (raw : runOp policy s m instr = .ok out) :
      Step plan proc policy pc s (if out.ok then yes else no) out.slots
  | denied (atPC : proc.code[pc]? = some (.step op yes no))
      (eligible : MayDeny op) : Step plan proc policy pc s no s
  | scheduled (atPC : proc.code[pc]? = some (.step op yes no))
      (obs : Provider.Observed proc.decl op s ok after) :
      Step plan proc policy pc s (if ok then yes else no) after
  | call (atPC : proc.code[pc]? = some (.step (.call name types args ws) yes no))
      (ok : Bool) (same : ∀ i, keeps plan i ok (.call name types args ws) = true → after[i]? = s[i]?) :
      Step plan proc policy pc s (if ok then yes else no) after

theorem carried (h : carries plan i held op ok) : held = true ∧ keeps plan i ok op := by
  simp only [carries,Bool.and_eq_true] at h
  exact ⟨h.1.1,h.2⟩

private theorem visited (path : Analysis.Visit (Step plan proc policy) start pc slots) (i : Nat) :
    ∃ held, Path proc.code plan i (pc,held) ∧ (held = true → slots[i]? = start[i]?) := by
  induction path with
  | entry => exact ⟨true,.root List.mem_cons_self,fun _ => rfl⟩
  | next prev step ih =>
    obtain ⟨held,seen,valid⟩ := ih
    cases step with
    | jump atPC => exact ⟨held,.step seen rfl (by simp [advance,atPC]),valid⟩
    | op atPC raw =>
      exact ⟨_,.step seen rfl (edge atPC (ordinary raw)),fun kept => (primitive_frame raw (carried kept).2).trans
        (valid (carried kept).1)⟩
    | denied atPC eligible =>
      exact ⟨_,.step seen rfl (edge (ok := false) atPC (.inr (denied eligible))),fun kept => valid (carried kept).1⟩
    | scheduled atPC obs =>
      exact ⟨_,.step seen rfl (edge atPC (scheduled obs)),fun kept => (scheduled_frame obs (carried kept).2).trans
        (valid (carried kept).1)⟩
    | call atPC exit same =>
      exact ⟨_,.step seen rfl (edge atPC (.inr rfl)),fun kept => (same _ (carried kept).2).trans
        (valid (carried kept).1)⟩

theorem on_exit {proc : CheckedProc} (checksKey : checks (bodies p) plan (name,i,ok) = true)
    (found : p.procs.find? (·.decl.name == name) = some proc)
    (path : Analysis.Visit (Step plan proc policy) start pc slots)
    (exits : proc.code[pc]? = some (.ret ok)) :
    slots[i]? = start[i]? := by
  obtain ⟨code,available,retains⟩ := checks_iff.mp checksKey
  obtain ⟨q,hit,rfl⟩ := body_of available
  cases Option.some.inj (hit.symm.trans found)
  obtain ⟨_,atPC,kept⟩ := visited path i
  apply kept
  simpa [intact,exits] using retains _ _ atPC

/-- Values promised unchanged on the selected return are restored to
    their original caller positions. -/
theorem returned_frame {parents : List (Nat × ByteView)} (accepted : validates p plan)
    (prepared : prepareCall s args ws = .ok (some (values, parents)))
    (found : p.procs.find? (·.decl.name == name) = some callee)
    (child : Analysis.Visit (Step plan callee policy) (entrySlots callee values) ret returned)
    (exits : callee.code[ret]? = some (.ret ok)) :
    ∀ i, keeps plan i ok (.call name types args ws) →
      (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? := by
  intro i test
  apply ScalarInputs.restore_plain (callee := callee) prepared
  intro j pair
  have passed := List.all_eq_true.mp test (i,j) pair
  have both : (name,j,ok) ∈ plan.toList ∧ ws.any (·.position == j) = false := by simpa using passed
  have valid := List.all_eq_true.mp accepted (name,j,ok) both.1
  exact ⟨both.2,on_exit valid found child exits⟩

/-- A validated plan restricts promises about native leaves to
    positions outside their actual arguments. -/
theorem native_frame {parents : List (Nat × ByteView)} (accepted : validates p plan)
    (found : p.procs.find? (·.decl.name == name) = some callee)
    (leaf : callee.decl.nativeLeaf = some provider) :
    ∀ i, keeps plan i ok (.call name types args ws) →
      (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? := by
  intro i test
  apply Range.call_other
  intro hit
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp hit
  have passed := List.all_eq_true.mp test (i,j) (List.mem_zipIdx_iff_getElem?.mpr here)
  have both : (name,j,ok) ∈ plan.toList ∧ ws.any (·.position == j) = false := by simpa using passed
  obtain ⟨_,available,_⟩ := checks_iff.mp (List.all_eq_true.mp accepted _ both.1)
  simp [bodies_none found (by simp [leaf])] at available

def SizedStep (plan : Plan) (proc : CheckedProc) (policy : RunPolicy) (i : Nat) (s : Slots) (j : Nat) (t : Slots) :=
  Step plan proc policy i s j t ∧ t.size = s.size

private theorem forgetSize (visit : Analysis.Visit (SizedStep plan proc policy) start pc slots) :
    Analysis.Visit (Step plan proc policy) start pc slots := by
  induction visit with
  | entry => exact .entry
  | next _ step ih => exact .next ih step.1

/-- Induct on both the caller prefix and the actual callee history. Recursive
    invocations need no termination assumption or trusted effect summary. -/
theorem suppliedSizedVisit (accepted : validates p plan = true)
    (history : Provider.History p policy supplied proc start pc slots) :
    Analysis.Visit (SizedStep plan proc policy) start pc slots := by
  induction history with
  | entry => exact .entry
  | jump _ atPC prior => exact .next prior ⟨.jump atPC,rfl⟩
  | op _ atPC raw prior => exact .next prior ⟨.op atPC raw,run_size raw⟩
  | denied _ atPC eligible prior => exact .next prior ⟨.denied atPC (Provider.mayDeny eligible),rfl⟩
  | scheduled _ atPC obs prior => exact .next prior ⟨.scheduled atPC obs,obs.size⟩
  | windowRefused _ atPC _ prior => exact .next prior ⟨.call atPC false (fun _ _ => rfl),rfl⟩
  | @call proc start pc s name types args ws yes no values parents callee ret returned ok
      _ atPC prepared found _ exits prior child =>
    exact .next prior ⟨.call atPC ok (returned_frame accepted prepared found (forgetSize child) exits),
      by simp [restoreArgs_size,moveArgs_size]⟩
  | @native proc start pc s name types args ws yes no values parents callee provider ok returned
      _ atPC prepared found leaf given prior =>
    exact .next prior ⟨.call atPC ok (native_frame accepted found leaf), by simp [restoreArgs_size,moveArgs_size]⟩

theorem suppliedVisit (accepted : validates p plan = true)
    (history : Provider.History p policy supplied proc start pc slots) :
    Analysis.Visit (Step plan proc policy) start pc slots :=
  forgetSize (suppliedSizedVisit accepted history)

theorem visit (accepted : validates p plan = true) (history : History p policy proc start pc slots) :
    Analysis.Visit (Step plan proc policy) start pc slots :=
  suppliedVisit accepted (Provider.History.lift (supplied := fun _ _ _ _ => False) history)

theorem preserved (accepted : validates p plan = true)
    (claim : (name,i,ok) ∈ plan)
    (found : p.procs.find? (·.decl.name == name) = some proc)
    (history : History p policy proc start pc slots) (exits : proc.code[pc]? = some (.ret ok)) :
    slots[i]? = start[i]? :=
  on_exit (List.all_eq_true.mp accepted _ (Std.HashSet.mem_toList.mpr claim)) found (visit accepted history) exits

end Vive.Core.CallFrame
