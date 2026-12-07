-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Frames

namespace Vive.Core.Optimizer.Elision
open Reference
open Loops.Incoming (length length_congr)

def Row.Holds (row : Row) (s : Slots) := ∀ g ∈ row, 0 ≤ g.eval (values s)

theorem Row.consequence (trueAt : Row.Holds row s) (used : row.entails g) : 0 ≤ g.eval (values s) := by
  rcases Bool.or_eq_true_iff.mp used with trivial_|known
  · exact Form.obvious_sound (bounded s) trivial_
  · obtain ⟨f,member,fit⟩ := List.any_eq_true.mp known
    obtain ⟨offset,terms⟩ := Bool.and_eq_true_iff.mp fit
    have same := beq_iff_eq.mp terms
    have lo := of_decide_eq_true offset
    have prior := trueAt f member
    unfold Form.eval at *
    rw [same] at prior
    omega

namespace Rule

private theorem size_plus (f g : Form) (scale : Int) (h : ∀ i k, (.size i,k) ∉ g.terms) :
    (.size i,k) ∈ (f.plus g scale).terms ↔ (.size i,k) ∈ f.terms := by
  unfold Form.plus; split
  · rfl
  · exact Terms.size_add_words _ _ _ h

private theorem size_arg (x : Arg) : (.size i,k) ∉ (Form.arg x).terms := by
  cases x <;> simp [Form.arg,Form.term,Form.literal]

/-- Every extent in an instruction inequality occurs with coefficient one. -/
theorem instruction_sizes (slots : Nat) (op : Op) (ok : Bool) :
    ∀ r ∈ instruction slots op ok, ∀ f ∈ [r.before,r.after,r.needs], ∀ i k,
      (.size i,k) ∈ f.terms → k = 1 := by
  unfold instruction arithmetic compare
  repeat' split
  all_goals
    simp [List.forall_mem_cons,lo,hi,mul,add,order,strict,Form.within,
      size_plus,size_arg,Form.literal,Form.term]

theorem factors_literal (r : Rule) (n : Int) :
    r.factors (.literal n) [] = [] := by
  have empty (xs : Terms) : xs.filterMap (fun _ => (none : Option Nat)) = [] := by simp
  simp [empty,factors,Form.literal,Form.coeff]
  rfl

end Rule

theorem Edge.alternative {e : Edge} (hit : needs ∈ e.alternatives goal hints) :
    ∃ slots, e.writes = some slots ∧
      (goal.untouched slots ∧ needs = [goal] ∨
       ∃ r ∈ e.rules, ∃ k ∈ r.factors goal hints, r.reduce goal slots k = some needs) := by
  unfold alternatives at hit
  cases source : e.writes with
  | none => simp [source] at hit
  | some slots =>
    refine ⟨slots,rfl,?_⟩
    simp only [source] at hit
    split at hit <;>
      simp only [List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_filterMap] at hit
    · exact hit.elim Or.inr (fun kept => .inl ⟨by assumption,kept⟩)
    · exact .inr hit

private theorem Edge.sound (step : Edge.applies e s t) (hit : needs ∈ e.alternatives goal hints)
    (all : Row.Holds needs s) : 0 ≤ goal.eval (values t) := by
  obtain ⟨slots,source,⟨unchanged,rfl⟩|⟨r,member,_,_,done⟩⟩ := alternative hit
  · rw [Form.frame (step.1 slots source) unchanged]
    exact all _ (by simp)
  · exact r.reduce_sound (step.1 slots source) (bounded s) (step.2 _ member) done all

theorem Certificate.enter (c : Certificate p inputs scope) (entered : scope.entry.Holds s) :
    (c.rows.getD scope.start []).Holds s := by
  obtain ⟨_,valid⟩ := c.checked
  exact fun _ h => Row.consequence entered (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 _ h)

theorem closed_next (valid : closed p inputs scope hints rows)
    (src : scope.member pc) (target : scope.member dst) (code : p.code[pc]? = some op)
    (edge : (dst,e) ∈ edges p.decl.slots.length inputs op) :
    ∀ g ∈ rows.getD dst [], ∃ needs ∈ e.alternatives g (hints.getD pc []),
      ∀ f ∈ needs, (rows.getD pc []).entails f := by
  obtain ⟨inside,hit⟩ := Array.getElem?_eq_some_iff.mp code
  have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 pc (List.mem_range.mpr inside)
  simp only [src,Bool.not_true,Bool.false_or,getElem!_pos p.code pc inside,hit] at here
  have there := List.all_eq_true.mp here (dst,e) edge
  simp only [target,Bool.not_true,Bool.false_or] at there
  intro g member
  obtain ⟨needs,chosen,proved⟩ := List.any_eq_true.mp (List.all_eq_true.mp there g member)
  exact ⟨needs,chosen,List.all_eq_true.mp proved⟩

theorem Certificate.next (c : Certificate p inputs scope) (prior : (c.rows.getD pc []).Holds s)
    (src : scope.member pc) (target : scope.member dst) (code : p.code[pc]? = some op)
    (edge : (dst,e) ∈ edges p.decl.slots.length inputs op) (actual : Edge.applies e s t) :
    (c.rows.getD dst []).Holds t := by
  obtain ⟨hints,valid⟩ := c.checked
  intro g member
  obtain ⟨needs,chosen,proved⟩ := closed_next valid src target code edge g member
  exact Edge.sound actual chosen (fun f h => Row.consequence prior (proved f h))

private theorem at_step {b : Bool} :
    (if b then yes else no, Edge.ofOp n inputs op b) ∈ edges n inputs (.step op yes no) := by
  cases b <;> simp [edges]

/-- A certified table therefore holds at every visit in the reference
    history, including a nested call that took its refusal edge. -/
theorem Certificate.unconditional (input : Frames.Valid prog inputs)
    (path : History prog policy proc init pc s) (shape : proc.decl.slots.length ≤ init.size)
    (c : Certificate proc inputs {}) : (c.rows.getD pc []).Holds s := by
  induction path with
  | entry => exact c.enter (fun _ h => by cases h)
  | jump _ code prev =>
    exact c.next (prev shape c) rfl rfl code List.mem_cons_self ⟨fun _ _ _ _ => rfl,by simp⟩
  | op h site raw prev =>
    exact c.next (prev shape c) rfl rfl site at_step (Edge.op raw (by rwa [h.frame_size]))
  | windowRefused _ code _ prev =>
    exact c.next (prev shape c) rfl rfl code (at_step (b := false)) ⟨fun _ _ _ _ => rfl,by simp [Edge.ofOp,Rule.instruction]⟩
  | call _ code prepared found body exits prev _ =>
    exact c.next (prev shape c) rfl rfl code at_step (Edge.call input prepared found body exits)

theorem Certificate.supplied (input : Frames.Supplied prog inputs grant)
    (path : Provider.History prog policy grant proc init pc s) (shape : proc.decl.slots.length ≤ init.size)
    (c : Certificate proc inputs {}) : (c.rows.getD pc []).Holds s := by
  induction path with
  | entry => exact c.enter (fun _ h => by cases h)
  | jump _ code prev =>
    exact c.next (prev shape c) rfl rfl code List.mem_cons_self ⟨fun _ _ _ _ => rfl,by simp⟩
  | op h site raw prev =>
    exact c.next (prev shape c) rfl rfl site at_step (Edge.op raw (by rwa [h.frame_size]))
  | denied _ site why prev =>
    exact c.next (prev shape c) rfl rfl site (at_step (b := false)) (Edge.denied (Provider.mayDeny why))
  | scheduled _ site event prev => exact c.next (prev shape c) rfl rfl site at_step (Edge.scheduled event)
  | native _ code prepared found leaf given prev =>
    exact c.next (prev shape c) rfl rfl code at_step (Edge.externalCall input prepared found leaf given)
  | windowRefused _ code _ prev =>
    exact c.next (prev shape c) rfl rfl code (at_step (b := false)) ⟨fun _ _ _ _ => rfl,by simp [Edge.ofOp,Rule.instruction]⟩
  | call _ code prepared found body exits prev _ =>
    exact c.next (prev shape c) rfl rfl code at_step (Edge.localCall input prepared found body exits)

theorem Certificate.safe_at (c : Certificate p inputs scope) (holds : (c.rows.getD pc []).Holds s)
    (selected : c.admits pc a = true) (addr : readArg s a.index = .ok i) (size : extent s a.owner = n) :
    i.toNat + a.width ≤ n := by
  have h := Row.consequence holds selected
  have index : (Form.arg a.index).eval (values s) = (i.toNat : Int) := by
    cases idx : a.index with
    | lit z => rw [idx] at addr; cases addr; simp [Form.arg]
    | reg j => rw [idx] at addr; simp [Form.arg,values,Range.seen addr]
  simp only [Form.fits,Form.within,Form.eval_plus,Form.eval_term,Form.eval_literal,index,values,
    size] at h
  omega

theorem Certificate.access (c : Certificate p inputs {}) (input : Frames.Valid prog inputs)
    (path : History prog policy p init pc s) (shape : p.decl.slots.length ≤ init.size)
    (selected : c.admits pc a = true) (addr : readArg s a.index = .ok i) (size : extent s a.owner = n) :
    i.toNat + a.width ≤ n :=
  c.safe_at (c.unconditional input path shape) selected addr size


/-- A guarded copy only follows internal edges. Calls may return arbitrary
    new values in all their actuals. No interprocedural claim is needed. -/
inductive Scope.Path (g : Scope) (p : CheckedProc) (policy : RunPolicy) (entry : Slots) :
    Nat → Slots → Prop where
  | enter : Path g p policy entry g.start entry
  | edge (prior : Path g p policy entry pc s) (here : g.member pc) (there : g.member dst)
      (step : RawStep p policy pc s dst t) : Path g p policy entry dst t

theorem opaque_call :
    (Edge.ofOp len .opaque (.call name types args ws) ok).applies s
      (restoreArgs (moveArgs s args) args returned) := by
  refine ⟨?_,by simp [Edge.ofOp,Rule.instruction]⟩
  intro changed h x kept
  cases h
  apply values_eq
  apply Range.call_other
  intro member
  apply kept
  apply List.mem_filter.mpr
  refine ⟨by simpa [Frames.opaque,InputPlan.writes] using member,?_⟩
  cases test : addressKept Frames.opaque.payload.get x.slot ok (.call name types args ws)
  · rfl
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp member
  have slot := List.all_eq_true.mp test (x.slot,j) (List.mem_zipIdx_iff_getElem?.mpr hit)
  simp [Frames.opaque,Thunk.get] at slot

private theorem crossing (step : RawStep p policy pc s dst t) (shape : p.decl.slots.length ≤ s.size) :
    ∃ ins e, p.code[pc]? = some ins ∧ (dst,e) ∈ edges p.decl.slots.length .opaque ins ∧ e.applies s t := by
  cases step with
  | jump code => exact ⟨_,_,code,List.mem_cons_self,fun _ _ _ _ => rfl,by simp⟩
  | op code raw => exact ⟨_,_,code,at_step,Edge.op raw shape⟩
  | denied site why => exact ⟨_,_,site,at_step (b := false),Edge.denied why⟩
  | scheduled site event => exact ⟨_,_,site,at_step,Edge.scheduled event⟩
  | windowRefused code =>
    exact ⟨_,_,code,at_step (b := false),fun _ _ _ _ => rfl,by simp [Edge.ofOp,Rule.instruction]⟩
  | call code _ _ => exact ⟨_,_,code,at_step,opaque_call⟩

theorem same_size (step : RawStep p policy pc s dst t) : s.size = t.size := by
  cases step with
  | jump _ | denied _ _ | windowRefused _ => rfl
  | scheduled _ event => exact event.size.symm
  | op _ raw => exact (Reference.run_size raw).symm
  | call _ _ _ => simp [restoreArgs_size,moveArgs_size]

theorem Certificate.guarded (c : Certificate p .opaque scope)
    (gate : scope.entry.Holds entry) (shape : p.decl.slots.length ≤ entry.size)
    (path : scope.Path p policy entry pc s) : (c.rows.getD pc []).Holds s := by
  suffices p.decl.slots.length ≤ s.size ∧ (c.rows.getD pc []).Holds s from this.2
  induction path with
  | enter => exact ⟨shape,c.enter gate⟩
  | edge _ here there step prior =>
    obtain ⟨_,_,code,edge,actual⟩ := crossing step prior.1
    exact ⟨(same_size step) ▸ prior.1,c.next prior.2 here there code edge actual⟩

theorem Sites.guarded (sites : Sites p .opaque scope)
    (gate : scope.entry.Holds entry) (shape : p.decl.slots.length ≤ entry.size)
    (path : scope.Path p policy entry pc s) (selected : sites.pcs.contains pc)
    (code : p.code[pc]?.bind Access.atInstr = some a)
    (index : readArg s a.index = .ok v) (size : extent s a.owner = n) : v.toNat + a.width ≤ n := by
  obtain ⟨c,admitted⟩ := sites.checked pc a selected code
  exact c.safe_at (c.guarded gate shape path) admitted index size


inductive Entered (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (policy : RunPolicy) :
    Slots → Prop where
  | first (zero : head = 0) : Entered p head inside policy s
  | next (before : Analysis.Visit (RawStep p policy) start pc s)
      (step : RawStep p policy pc s head t) (outside : inside.contains pc = false) :
      Entered p head inside policy t

theorem AtEntry.holds (cert : AtEntry p head inside facts) (shape : p.decl.slots.length ≤ s.size)
    (entry : Entered p head inside policy s) : facts.Holds s := by
  have direct : facts.all Form.obvious → facts.Holds s :=
    fun all _ h => Form.obvious_sound (bounded s) (List.all_eq_true.mp all _ h)
  rcases cert with trivial_|⟨c,verified⟩
  · exact direct trivial_
  obtain ⟨first,checked⟩ := Bool.and_eq_true_iff.mp verified
  cases entry with
  | first zero => exact direct (by simpa [zero] using first)
  | @next start pc prev _ path step outside =>
    have priorShape := (same_size step).symm ▸ shape
    have walk : Scope.Path {} p policy start pc prev ∧ prev.size = start.size := by
      clear shape priorShape direct step outside
      induction path with
      | entry => exact ⟨.enter,rfl⟩
      | next _ edge ih => exact ⟨.edge ih.1 rfl rfl edge,(same_size edge).symm.trans ih.2⟩
    have factsBefore := c.guarded (by simp [Row.Holds]) (walk.2 ▸ priorShape) walk.1
    obtain ⟨ins,e,site,edge,real⟩ := crossing step priorShape
    obtain ⟨bound,code⟩ := Array.getElem?_eq_some_iff.mp site
    have here := List.all_eq_true.mp checked pc (List.mem_range.mpr bound)
    simp only [outside,Bool.false_or,getElem!_pos p.code pc bound,code] at here
    have reached := List.all_eq_true.mp here (head,e) edge
    simp only [bne_self_eq_false,Bool.false_or] at reached
    intro g used
    obtain ⟨needs,allowed,required⟩ := List.any_eq_true.mp (List.all_eq_true.mp reached g used)
    exact Edge.sound real allowed (fun _ h => Row.consequence factsBefore (List.all_eq_true.mp required _ h))

end Vive.Core.Optimizer.Elision
