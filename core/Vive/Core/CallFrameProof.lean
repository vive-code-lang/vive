-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Checks
import Vive.Core.Reference.RawStep
import Vive.Core.Reference.Provider.History
import Vive.Core.ScalarForwarding

namespace Vive.Core.CallFrame
open Reference

theorem keeps_call_empty : keeps {} i ok (.call name ts args ws) ↔ i ∉ args := by
  simp only [keeps_call,List.mk_mem_zipIdx_iff_getElem?]
  simp [List.mem_iff_getElem?]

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
  · exact ScalarInputs.primitiveKeeps_eq i op ok

theorem unpassed (kept : keeps {} i ok (.call name types args ws)) :
    (restoreArgs (moveArgs s args) args out)[i]? = s[i]? :=
  Range.call_other s out args i (keeps_call_empty.mp kept)

theorem primitive_frame (raw : runOp policy s m op = .ok out)
    (kept : keeps plan i out.ok op = true) : out.slots[i]? = s[i]? := by
  cases op <;> first | exact ScalarInputs.primitive_keeps_edge raw kept | cases raw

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

/-- Without callee promises, even arbitrary replies preserve unpassed slots. -/
theorem rawStep (step : RawStep proc policy pc s dst t) : Step {} proc policy pc s dst t := by
  cases step with
  | jump site => exact .jump site
  | op site raw => exact .op site raw
  | denied site reason => exact .denied site reason
  | scheduled site obs => exact .scheduled site obs
  | windowRefused site => exact .call site false (fun _ _ => rfl)
  | call site ok _ => exact .call site ok (fun _ => unpassed)

/-- A primitive supplies its computed result. Other outcomes expose
    the selected edge and the frame slots known to survive it. -/
theorem Step.casesEffect {q : CheckedProc} {motive : ∀ j a, Step plan q policy pc s j a → Prop}
    (taken : Step plan q policy pc s dst t)
    (jump : ∀ {j} (site : q.code[pc]? = some (.jump j)), motive j s (.jump site))
    (op : ∀ {instr y n m out} (site : q.code[pc]? = some (.step instr y n))
      (ran : runOp policy s m instr = .ok out), motive _ _ (.op site ran))
    (other : ∀ {instr y n ok t} {path : Step plan q policy pc s (if ok then y else n) t},
      q.code[pc]? = some (.step instr y n) → RawStep.external instr → (ok = true ∨ canRefuse instr) →
      (∀ i, keeps plan i ok instr → t[i]? = s[i]?) → motive _ _ path) :
    motive dst t taken := by
  cases taken with
  | jump site => exact jump site
  | op site raw => exact op site raw
  | denied site why =>
    exact other (ok := false) site (by cases why <;> rfl) (.inr (CallFrame.denied why)) (fun _ _ => rfl)
  | scheduled site obs =>
    exact other site (by cases obs <;> rfl) (CallFrame.scheduled obs) (fun _ => scheduled_frame obs)
  | call site _ same => exact other site rfl (.inr rfl) same

theorem carried (h : carries plan i held op ok view) : held = true ∧ keeps plan i ok op view := by
  simp only [carries,Bool.and_eq_true] at h
  exact ⟨h.1.1,h.2⟩

/-- When the path still holds a slot, the selected observation agrees with entry. -/
def Observed (view : Observation) (see : Slots → Nat → α) (plan : Plan) (q : CheckedProc)
    (start : Slots) (pc : Nat) (s : Slots) :=
  ∀ i, ∃ held, Path q.code plan i (pc,held) view ∧ (held = true → see s i = see start i)

variable {see : Slots → Nat → α}

theorem Observed.entry : Observed view see plan q start 0 start :=
  fun _ => ⟨true,.root List.mem_cons_self,fun _ => rfl⟩

theorem Observed.jump (prev : Observed view see plan q start pc s) (site : q.code[pc]? = some (.jump dst)) :
    Observed view see plan q start dst s := by
  intro i
  obtain ⟨held,path,same⟩ := prev i
  exact ⟨held,.step path rfl (by simp [advance,site]),same⟩

theorem Observed.step (prev : Observed view see plan q start pc s) (site : q.code[pc]? = some (.step op y n))
    (legal : ok = true ∨ canRefuse op) (keep : ∀ i, keeps plan i ok op view → see t i = see s i) :
    Observed view see plan q start (if ok then y else n) t := by
  intro i
  obtain ⟨held,path,same⟩ := prev i
  exact ⟨_,.step path rfl (edge site legal),fun hit => (keep i (carried hit).2).trans (same (carried hit).1)⟩

theorem Observed.exit (seen : Observed view see plan proc start pc slots)
    (checksKey : checks (bodies p) plan (name,i,ok) view)
    (found : p.procs.find? (·.decl.name == name) = some proc) (exits : proc.code[pc]? = some (.ret ok)) :
    see slots i = see start i := by
  obtain ⟨code,available,retains⟩ := checks_iff.mp checksKey
  obtain ⟨q,hit,rfl⟩ := body_of available
  cases Option.some.inj (hit.symm.trans found)
  obtain ⟨_,atPC,kept⟩ := seen i
  apply kept
  simpa [intact,exits] using retains _ _ atPC

private theorem visited (path : Analysis.Visit (Step plan proc policy) start pc s) :
    Observed .slot (fun slots i => slots[i]?) plan proc start pc s := by
  induction path with
  | entry => exact .entry
  | next _ taken prev =>
    cases taken using Step.casesEffect with
    | jump site => exact prev.jump site
    | op site raw => exact prev.step site (ordinary raw) (fun _ => primitive_frame raw)
    | other site _ legal same => exact prev.step site legal same

theorem on_exit {proc : CheckedProc} (checksKey : checks (bodies p) plan (name,i,ok) = true)
    (found : p.procs.find? (·.decl.name == name) = some proc)
    (path : Analysis.Visit (Step plan proc policy) start pc slots)
    (exits : proc.code[pc]? = some (.ret ok)) :
    slots[i]? = start[i]? :=
  (visited path).exit checksKey found exits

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
  obtain ⟨has,plain⟩ := keeps_call.mp test _ pair
  have valid := List.all_eq_true.mp accepted _ (Std.HashSet.mem_toList.mpr has)
  exact ⟨plain,on_exit valid found child exits⟩

/-- A validated plan restricts promises about native leaves to
    positions outside their actual arguments. -/
theorem native_frame {parents : List (Nat × ByteView)} (accepted : closed (bodies p) plan view)
    (found : p.procs.find? (·.decl.name == name) = some callee)
    (leaf : callee.decl.nativeLeaf = some provider) :
    ∀ i, keeps plan i ok (.call name types args ws) view →
      (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? := by
  intro i test
  apply Range.call_other
  intro hit
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp hit
  have held := (keeps_call.mp test j (List.mem_zipIdx_iff_getElem?.mpr here)).1
  obtain ⟨_,available,_⟩ := checks_iff.mp (List.all_eq_true.mp accepted _ (Std.HashSet.mem_toList.mpr held))
  simp [bodies_none found (by simp [leaf])] at available

def SizedStep (plan : Plan) (proc : CheckedProc) (policy : RunPolicy) (i : Nat) (s : Slots) (j : Nat) (t : Slots) :=
  Step plan proc policy i s j t ∧ t.size = s.size

/-- Every raw visit keeps the frame size, even with an arbitrary reply. -/
theorem rawSizedVisit (path : Analysis.Visit (RawStep proc policy) start pc slots) :
    Analysis.Visit (SizedStep {} proc policy) start pc slots := by
  induction path with
  | entry => exact .entry
  | next prior step ih =>
    exact .next ih ⟨rawStep step,(RawStep.size (.next prior step)).trans (RawStep.size prior).symm⟩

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
