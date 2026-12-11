-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Flow
import Vive.Core.Reference.FrameOccupancy.Composition.Frames
import Vive.Core.ForeignWords

/-! A foreign word crosses the ABI by value. The default optimizer
certificate assumes only typed replies. A second certificate admits the
value-preservation premise at the selected formal positions. -/

namespace Vive.Compiler.Optimization
open Core Reference

def ByValue : Provider.Supply := fun d args _ returned =>
  ∀ i, Foreign.retainedInput d i → returned[i]? = some args[i]!

theorem returnedWords_byValue : ByValue d args ok (Foreign.returnedWords d args ok staged) :=
  fun _ retained => Foreign.returned_input retained

inductive Assumptions where
  | frame | byValue | unrestricted
  deriving DecidableEq

def Assumptions.grant (mode : Assumptions) (p : Checked) : Provider.Supply :=
  match mode with
  | .frame => FrameOccupancy.Composition.Supply p.records
  | .unrestricted => fun _ _ _ _ => True
  | .byValue => fun d args ok ret => FrameOccupancy.Composition.Supply p.records d args ok ret ∧ ByValue d args ok ret

theorem Assumptions.typed {mode : Assumptions} {p : Checked} (provided : mode ≠ .unrestricted)
    (given : mode.grant p d args ok ret) : FrameOccupancy.Composition.Supply p.records d args ok ret := by
  cases mode with
  | frame => exact given
  | byValue => exact given.1
  | unrestricted => contradiction

structure Scope where
  program : Program
  mode : Assumptions := .frame

instance : Coe Program Scope where
  coe p := ⟨p,.frame⟩

private def words (p : Checked) := ScalarInputs.planFormals (ScalarInputs.buildPlan p)

private theorem keptScheduled (h : Provider.Observed d op s ok t) (kept : ScalarInputs.primitiveKeeps i op) :
    t[i]? = s[i]? := by
  cases h <;> first | rfl | contradiction

private theorem returned_at (member : (name,i) ∈ words p) (found : p.procs.find? (·.decl.name == name) = some proc)
    (leaf : proc.decl.nativeLeaf = some provider) (answer : ByValue proc.decl args ok ret) (inside : i < args.size) :
    ret[i]? = (entrySlots proc args)[i]? := by
  have eligible := (ScalarInputs.buildPlan_foreign_input p member (by simpa [Checked.findProc?_eq] using found) (by simp [leaf])).1
  simpa [entrySlots, Array.getElem?_append_left inside, getElem!_pos args i inside, inside] using answer i eligible

private theorem held (path : Provider.History p policy (Assumptions.byValue.grant p) proc start pc s) :
    ∀ name i, p.procs.find? (·.decl.name == name) = some proc → (name,i) ∈ words p → s[i]? = start[i]? := by
  have approved {name i proc} {pc : Nat} {ins} (found : p.procs.find? (·.decl.name == name) = some proc)
      (member : (name,i) ∈ words p) (site : proc.code[pc]? = some ins) : ScalarInputs.permits (words p) i ins := by
    have row : ScalarInputs.eligible proc i = true ∧ proc.code.all (ScalarInputs.permits (words p) i) = true := by
      simpa [ScalarInputs.validates,found,words] using List.all_eq_true.mp (ScalarInputs.buildPlan_closed p) (name,i) member
    obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
    simpa [eq] using Array.all_eq_true.mp row.2 pc bound
  induction path with
  | entry => intro _ _ _ _; rfl
  | jump _ _ prior | denied _ _ _ prior | windowRefused _ _ _ prior => exact prior
  | @op _ _ _ _ op _ _ _ _ _ site raw prior =>
    intro name i found member
    have test := approved found member site
    have keeps : ScalarInputs.primitiveKeeps i op := by cases op <;> first | exact test | cases raw
    exact (ScalarInputs.primitive_keeps raw keeps).trans (prior name i found member)
  | @scheduled _ _ _ _ op _ _ _ _ _ site obs prior =>
    intro name i found member
    have test := approved found member site
    have keeps : ScalarInputs.primitiveKeeps i op := by cases obs <;> exact test
    exact (keptScheduled obs keeps).trans (prior name i found member)
  | call _ site prep hit _ _ prior child =>
    intro name i found member
    apply Eq.trans _ (prior name i found member)
    apply ScalarInputs.restore_plain prep
    intro j pair
    have passed := List.all_eq_true.mp (approved found member site) (i,j) pair
    simp at passed
    exact ⟨by simpa using passed.2,child _ _ hit passed.1⟩
  | native _ site prep hit leaf answer prior =>
    intro name i found member
    apply Eq.trans _ (prior name i found member)
    apply ScalarInputs.restore_plain prep
    intro j pair
    have passed := List.all_eq_true.mp (approved found member site) (i,j) pair
    simp at passed
    have bound := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pair)).1
    exact ⟨by simpa using passed.2, returned_at passed.1 hit leaf answer.2 (by rwa [prepare_size prep])⟩

private def enriched (p : Checked) : CallFrame.Plan :=
  let claims := (words p).flatMap CallFrame.exits
  Std.HashSet.ofList (claims ++ (Flow.retention p).toList)

def preserved (p : Checked) (mode : Assumptions := .frame) := Thunk.mk fun _ =>
  match mode with
  | .frame | .unrestricted => Flow.retention p
  | .byValue => enriched p

private theorem classify (accepted : CallFrame.keeps (enriched p) i ok (.call name ts args ws))
    (pair : (i,j) ∈ args.zipIdx) :
    ws.any (·.position == j) = false ∧ ((name,j) ∈ words p ∨ CallFrame.checks (CallFrame.bodies p) (Flow.retention p) (name,j,ok)) := by
  have passed := List.all_eq_true.mp accepted (i,j) pair
  have both : (name,j,ok) ∈ enriched p ∧ ws.any (·.position == j) = false := by simpa using passed
  refine ⟨both.2,?_⟩
  have found : (enriched p).contains (name,j,ok) = true := both.1
  simp only [enriched,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_append] at found
  rcases found with supplied | standard
  · obtain ⟨key,here,hit⟩ := List.mem_flatMap.mp supplied
    rcases key with ⟨n,k⟩
    simp [CallFrame.exits] at hit
    rcases hit with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> exact .inl here
  exact .inr (List.all_eq_true.mp (Flow.validated (p := p)) _ standard)

theorem visited {mode : Assumptions} (path : Provider.History p policy (mode.grant p) proc start pc s) :
    Analysis.Visit (CallFrame.SizedStep (preserved p mode).get proc policy) start pc s := by
  cases mode
  case frame | unrestricted => exact CallFrame.suppliedSizedVisit Flow.validated path
  induction path with
  | entry => exact .entry
  | jump _ atPC prior => exact .next prior ⟨.jump atPC,rfl⟩
  | op _ atPC raw prior => exact .next prior ⟨.op atPC raw,run_size raw⟩
  | denied _ atPC eligible prior => exact .next prior ⟨.denied atPC (Provider.mayDeny eligible),rfl⟩
  | scheduled _ atPC obs prior => exact .next prior ⟨.scheduled atPC obs,obs.size⟩
  | windowRefused _ atPC _ prior => exact .next prior ⟨.call atPC false (fun _ _ => rfl),rfl⟩
  | call _ site prep hit child exit prior _ =>
    refine .next prior ⟨.call site _ ?_, by simp [restoreArgs_size,moveArgs_size]⟩
    intro i test
    apply ScalarInputs.restore_plain prep
    intro j pair
    obtain ⟨plain,supplied|standard⟩ := classify test pair
    · exact ⟨plain,held child _ _ hit supplied⟩
    · exact ⟨plain,CallFrame.on_exit standard hit (CallFrame.suppliedVisit Flow.validated child) exit⟩
  | native _ site prep hit leaf answer prior =>
    refine .next prior ⟨.call site _ ?_, by simp [restoreArgs_size,moveArgs_size]⟩
    intro i test
    apply ScalarInputs.restore_plain prep
    intro j pair
    obtain ⟨plain,supplied|standard⟩ := classify test pair
    · have bound := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pair)).1
      exact ⟨plain,returned_at supplied hit leaf answer.2 (by rwa [prepare_size prep])⟩
    · obtain ⟨_,exists_,_⟩ := CallFrame.checks_iff.mp standard
      simp [CallFrame.bodies_none hit (by simp [leaf])] at exists_

end Vive.Compiler.Optimization
