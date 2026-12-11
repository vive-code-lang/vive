-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Retention
import Vive.Core.Reference.Provider.Prefix
import Vive.Core.CallFrameProof
import Vive.Core.ByteInputsProof

namespace Vive.Core.Reference.Provider

/-- Entry to an activation. Both arms of a fork see the same pre-launch
    frame. In particular the right arm need not wait for a left result. -/
inductive LaunchPC (q : CheckedProc) : Nat → Nat → Prop where
  | current : LaunchPC q i i
  | sibling (left : q.code[i]? = some (.step (.call n ts xs []) j no)) : LaunchPC q i j

inductive Arrival (p : Checked) (policy : RunPolicy) (grant : Supply) (root : CheckedProc) (initial : Slots) :
    CheckedProc → Slots → Prop where
  | root : Arrival p policy grant root initial root initial
  | called (outer : Arrival p policy grant root initial q start)
      (path : History p policy grant q start pc slots) (launch : LaunchPC q pc i)
      (site : q.code[i]? = some (.step (.call name ts xs ws) yes no))
      (prepared : prepareCall slots xs ws = .ok (some (actual,parents)))
      (found : p.procs.find? (·.decl.name == name) = some proc) :
      Arrival p policy grant root initial proc (entrySlots proc actual)

theorem Arrival.saved {root : CheckedProc} (outer : Arrival p policy grant parent entry root initial)
    (stack : SavedPath p policy grant root initial proc start ks) :
    Arrival p policy grant parent entry proc start := by
  induction stack with
  | root => exact outer
  | push _ path site prepared found _ ih => exact .called ih path .current site prepared found

theorem Arrival.member {root : CheckedProc} (h : Arrival p policy grant root initial proc start) (member : root ∈ p.procs) :
    proc ∈ p.procs := by
  cases h with
  | root => exact member
  | called _ _ _ _ _ found => exact List.mem_of_find?_eq_some found

theorem Arrival.size {root : CheckedProc} (h : Arrival p policy grant root initial proc start) (member : root ∈ p.procs)
    (shape : initial.size = root.decl.slots.length) (arity : incomingArity p proc) :
    start.size = proc.decl.slots.length := by
  cases h with
  | root => exact shape
  | called outer _ _ site prepared found =>
    obtain ⟨bound,code⟩ := Array.getElem?_eq_some_iff.mp site
    have checked := Array.all_eq_true.mp (List.all_eq_true.mp arity _ (outer.member member)) _ bound
    have match_ := List.find?_some found
    have name : proc.decl.name = _ := beq_iff_eq.mp match_
    simp [acceptsArity,code,name] at checked
    simp [entrySlots,Proc.slots,prepare_size prepared,checked]

end Vive.Core.Reference.Provider

namespace Vive.Core.InputPlan
open Reference

/-- Provider writes concern only the retained positions of this selected
    declaration. Writes to other formals and memory are unconstrained. -/
def Retained (inputs : InputPlan) (d : Proc) (entry after : Slots) :=
  ∀ i ∈ inputs.getD d.name [], after[i]? = entry[i]?

def Agrees (inputs : InputPlan) (grant : Provider.Supply) :=
  ∀ d args ok ret, grant d args ok ret → inputs.Retained d args ret

structure Held (p : Checked) (inputs : InputPlan) (grant : Provider.Supply) : Prop where
  provider : inputs.Agrees grant
  source : ∀ {proc start pc s policy}, proc ∈ p.procs →
    Provider.History p policy grant proc start pc s → inputs.Retained proc.decl start s

theorem entered_arg (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (pair : (i,j) ∈ args.zipIdx) : (entrySlots q actual)[j]? = actual[j]? := by
  rw [entrySlots,Array.getElem?_append_left]
  rw [prepare_size prepared]
  exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp pair)).1

private theorem returns (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (kept : ∀ j, (i,j) ∈ args.zipIdx → returned[j]? = actual[j]?) :
    (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? :=
  ScalarInputs.restoreArgs_preserves_slot _ _ _ fun j pair => ByteInputs.restores_input prepared pair (kept j pair)

theorem retained_at (checked : retention p inputs) (grant : inputs.Agrees supplied) : Held p inputs supplied := by
  refine ⟨grant,?_⟩
  have atPC {q i} {pc : Nat} {ins} (member : q ∈ p.procs)
      (used : i ∈ inputs.getD q.decl.name []) (site : q.code[pc]? = some ins) : retains inputs q.decl i ins := by
    have row := List.all_eq_true.mp (List.all_eq_true.mp checked q member) i used
    obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
    simpa [eq] using Array.all_eq_true.mp row pc bound
  intro proc start pc s policy member h
  induction h with
  | entry => intro _ _; rfl
  | jump _ _ ih | denied _ _ _ ih | windowRefused _ _ _ ih => exact ih member
  | scheduled _ site step prior =>
    intro i used
    apply Eq.trans _ (prior member i used)
    have test := atPC member used site
    cases step <;> try rfl
    case cleared => exact Range.moved_other _ _ i (by simpa [retains] using test)
    all_goals apply Range.set_other; simpa [retains,ne_comm] using test
  | @op q start pc s op yes no m out _ site raw prior =>
    intro i used
    apply Eq.trans _ (prior member i used)
    have test := atPC member used site
    have both : (CallFrame.keeps {} i true op && CallFrame.keeps {} i false op) = true := by
      cases op <;> first | exact test | cases raw
    apply CallFrame.primitive_frame (plan := {}) raw
    rcases Bool.and_eq_true_iff.mp both with ⟨yes,no⟩
    cases out.ok <;> assumption
  | call _ site prepared found _ _ prev child =>
    intro i used
    apply Eq.trans _ (prev member i used)
    apply returns prepared
    intro j pair
    have kept := List.all_eq_true.mp (atPC member used site) (i,j) pair
    have named := List.find?_some found; simp only [beq_iff_eq] at named
    exact (child (List.mem_of_find?_eq_some found) j (by simpa [named] using kept)).trans (entered_arg prepared pair)
  | native _ site prepared found _ given prev =>
    intro i used
    apply Eq.trans _ (prev member i used)
    apply returns prepared
    intro j pair
    have kept := List.all_eq_true.mp (atPC member used site) (i,j) pair
    have named := List.find?_some found; simp only [beq_iff_eq] at named
    exact grant _ _ _ _ given j (by simpa [named] using kept)

theorem outside {inputs : InputPlan} {args : List Nat} (notWritten : i ∉ inputs.writes name args) (pair : (i,j) ∈ args.zipIdx) :
    j ∈ inputs.getD name [] := by
  by_cases h : j ∈ inputs.getD name []
  · exact h
  exfalso
  apply notWritten
  unfold writes
  dsimp only
  split
  · exact List.fst_mem_of_mem_zipIdx pair
  · exact List.mem_filterMap.mpr ⟨(i,j),pair,by simp [List.contains_iff_mem,h]⟩

theorem Held.call (h : Held p inputs grant) (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (found : p.procs.find? (·.decl.name == name) = some q)
    (child : Provider.History p policy grant q (entrySlots q actual) pc returned)
    (kept : i ∉ inputs.writes name args) :
    (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? := by
  have named := List.find?_some found; simp only [beq_iff_eq] at named
  apply returns prepared
  intro j pair
  have held := h.source (List.mem_of_find?_eq_some found) child
  exact (held j (by rw [named]; exact outside kept pair)).trans (entered_arg prepared pair)

theorem Held.native (h : Held p inputs grant) (prepared : prepareCall s args ws = .ok (some (actual,parents)))
    (found : p.procs.find? (·.decl.name == name) = some q) (reply : grant q.decl actual ok returned)
    (kept : i ∉ inputs.writes name args) :
    (restoreArgs (moveArgs s args) args (restoreParents parents returned))[i]? = s[i]? := by
  have named := List.find?_some found; simp only [beq_iff_eq] at named
  exact returns prepared (fun _ pair => h.provider _ _ _ _ reply _ (by rw [named]; exact outside kept pair))

end Vive.Core.InputPlan
