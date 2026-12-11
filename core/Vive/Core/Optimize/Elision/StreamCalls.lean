-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.StreamProof

namespace Vive.Core.Optimizer.Elision.Stream
open Reference

/-- Project a single caller transition, retaining the actual callee and
    its history only where a scoped call returns. A native leaf can supply
    any outputs. A rejected window leaves the caller unchanged. -/
inductive Event (graph : Checked) (policy : RunPolicy) (supply : Provider.Supply) (p : CheckedProc) :
    Relation where
  | primitive (step : RawStep p policy pc s dst t)
      (other : ¬(p.code[pc]? matches some (.step (.call ..) ..))) :
      Event graph policy supply p pc s dst t
  | refusal (atPC : p.code[pc]? = some (.step (.call name types args (w::ws)) yes no)) :
      Event graph policy supply p pc s no s
  | returned (atPC : p.code[pc]? = some (.step (.call name types args ws) yes no))
      (prepared : prepareCall s args ws = .ok (some (actual,parents)))
      (found : graph.procs.find? (·.decl.name == name) = some q)
      (done : (∃ ret, Provider.History graph policy supply q (entrySlots q actual) ret result ∧
                       q.code[ret]? = some (.ret ok)) ∨ q.decl.nativeLeaf.isSome) :
      Event graph policy supply p pc s (if ok then yes else no)
        (restoreArgs (moveArgs s args) args (restoreParents parents result))

theorem execution (history : Provider.History graph policy supply p entry pc s) :
    Analysis.Visit (Event graph policy supply p) entry pc s := by
  induction history with
  | entry => exact .entry
  | jump _ site prev => exact prev.next (.primitive (.jump site) (by simp [site]))
  | op _ site raw prev =>
    apply prev.next (.primitive (.op site raw) ?_)
    rw [site]; split <;> simp_all; cases raw
  | scheduled _ site event prev =>
    exact prev.next (.primitive (.scheduled site event) (by rw [site]; cases event <;> simp))
  | denied _ site may prev =>
    have deny := Provider.mayDeny may
    exact prev.next (.primitive (.denied site deny) (by rw [site]; cases deny <;> simp))
  | windowRefused _ site _ prev => exact prev.next (.refusal site)
  | call _ site prep lookup body exitAt prev _ =>
    exact prev.next (.returned site prep lookup (.inl ⟨_,body,exitAt⟩))
  | native _ site prep lookup leaf _ prev =>
    exact prev.next (.returned site prep lookup (.inr (by simp [leaf])))

private theorem otherArcs (other : ¬(some ins matches some (.step (.call ..) ..))) :
    arcs slots ins inputs = arcs slots ins .opaque := by
  unfold arcs Instr.mapEdges IR.Instruction.mapEdges
  split
  · rfl
  · rename_i op yes no
    have keeps (b : Bool) : writes inputs op b = writes .opaque op b := by
      unfold writes
      split
      · exact (other rfl).elim
      all_goals rfl
    simp only [Arc.ofOp,keeps]
  all_goals rfl

private theorem subset (supported : claims.all plan.contains)
    (accepted : addressKept (frame claims).payload.get i ok (.call name types args ws)) :
    addressKept plan i ok (.call name types args ws) := by
  apply List.all_eq_true.mpr
  intro pair mem
  obtain ⟨actual,j⟩ := pair
  have original := List.all_eq_true.mp accepted _ mem
  rcases Bool.or_eq_true_iff.mp original with other|match_
  · exact Bool.or_eq_true_iff.mpr (.inl other)
  obtain ⟨key,away⟩ := Bool.and_eq_true_iff.mp match_
  have known : (name,j,ok) ∈ claims := by simpa [frame,Thunk.get] using key
  exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp supported _ known,away⟩))

theorem Event.project (edge : Event graph policy supply p pc s dst t)
    (valid : Authorized graph plan) (supported : claims.all plan.contains) :
    Step (frame claims) p policy pc s dst t := by
  cases edge with
  | primitive raw other =>
    refine ⟨raw,fun shape => ?_⟩
    obtain ⟨_,ins,e,atPC,hit,apply⟩ := projected raw shape
    rw [atPC] at other
    exact ⟨ins,e,atPC,by rwa [otherArcs other],apply⟩
  | refusal site =>
    exact ⟨.windowRefused site,fun _ => ⟨_,_,site,stepped (b:=false),fun _ _ _ _ => rfl,by simp [Arc.ofOp,result?]⟩⟩
  | @returned _ _ args ws actual parents name q result ok yes no types site prep lookup done =>
    refine ⟨.call site _ _,fun _ => ⟨_,_,site,stepped,?_,by simp [Arc.ofOp,result?]⟩⟩
    intro changed hit x absent
    cases hit
    by_cases held : x.slot ∈ args
    · apply call_value valid prep lookup done (types:=types)
      apply subset supported
      exact (frame claims).exempt (by simpa [frame,InputPlan.writes] using held) absent
    · exact values_eq (Range.call_other _ _ _ _ held)

/-- A plan without local dependencies admits any raw return, with no
    graph assumption at all. -/
theorem Segment.unrestricted (path : Segment (RawStep p policy) members head init j pc s) :
    Path (frame []) p policy members head init j pc s :=
  path.map Step.unrestricted

private theorem Event.raw (event : Event graph policy supply p pc s dst t) : RawStep p policy pc s dst t := by
  cases event with
  | primitive raw _ => exact raw
  | refusal site => exact .windowRefused site
  | returned site _ _ _ => exact .call site _ _

/-- Recover the current lap from the most recent external entry. The
    source prefix may include earlier completed activations of this loop. -/
theorem active (single : singleEntry p head members)
    (history : Provider.History graph policy supply p start pc s) (here : members.contains pc) :
    ∃ init lap, init.size = start.size ∧ Entered p head members policy init ∧
      Segment (Event graph policy supply p) members head init lap pc s := by
  have trace := execution history
  clear history
  suffices Analysis.Visit (RawStep p policy) start pc s ∧
      (members.contains pc → ∃ init lap, init.size = start.size ∧ Entered p head members policy init ∧
        Segment (Event graph policy supply p) members head init lap pc s) from this.2 here
  clear here
  induction trace with
  | entry =>
    refine ⟨.entry,fun here => ?_⟩
    have atZero : 0 = head := by simpa [here] using (Bool.and_eq_true_iff.mp single).1
    subst head
    exact ⟨_,0,rfl,.first rfl,.enter⟩
  | @next pc s dst t _ edge previous =>
    have reached := previous.1.next edge.raw
    refine ⟨reached,fun here => ?_⟩
    cases before : members.contains pc
    · have destination := external single edge.raw before here
      subst dst
      exact ⟨_,0,RawStep.size reached,.next previous.1 edge.raw before,.enter⟩
    · obtain ⟨init,j,size,start_,path⟩ := previous.2 before
      exact ⟨_,_,size,start_,path.edge before here edge⟩
end Vive.Core.Optimizer.Elision.Stream
