-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Selection
import Vive.Core.Typing.Check

namespace Vive.Core.Typing

private theorem exact_binding {quiet : String → Bool} {pairs : List (List Ty × String)} (hit : pairs.lookup types = some name)
    (all : pairs.all (fun item => quiet item.2)) : quiet name = true := by
  induction pairs with
  | nil => contradiction
  | cons x more ih =>
    simp only [List.all_cons,Bool.and_eq_true] at all
    obtain ⟨ts,target⟩ := x
    simp only [List.lookup] at hit
    split at hit
    · cases Option.some.inj hit; exact all.1
    · exact ih hit all.2

/-- Omitting a call's ordinary refusal edge is justified by the
    selected body too, even in a generic worker with exact overrides. -/
theorem selected_exit (guarantee : (env p d plan).withoutErr name)
    (chosen : p.methods.select ⟨name,types⟩ = .ok target) :
    Found (p.findProc? target.name) (fun q => q.decl.fixedExit q.code) := by
  let quiet := fun n => (p.findProc? n).any (fun q => q.decl.fixedExit q.code)
  have ready : quiet target.name := by
    obtain ⟨base,others⟩ := Bool.and_eq_true_iff.mp guarantee
    cases b : p.methods.lookup name with
    | none =>
      simp [MethodTable.select,b,pure,Except.pure] at chosen
      cases chosen; exact base
    | some bindings =>
      simp only [b,Option.all_some,ProcedureBindings.fixedExits,Bool.and_eq_true] at others
      cases binding : bindings.targets.lookup types with
      | some n =>
        simp [MethodTable.select,ProcedureBindings.choose,b,binding,pure,Except.pure] at chosen
        cases chosen; exact exact_binding binding others.2
      | none =>
        simp [MethodTable.select,ProcedureBindings.choose,b,binding,ProcedureBindings.receiverTarget?,others.1,pure,Except.pure] at chosen
        cases chosen; exact base
  unfold quiet at ready
  cases hit : p.findProc? target.name <;> rw [hit] at ready
  · contradiction
  · exact ⟨_,rfl,ready⟩

private theorem update_elsewhere {f : Frame} {edits : List (Nat × SlotState)}
    (other : ∀ e ∈ edits, e.1 ≠ i) :
    (edits.foldl (fun a (k,v) => a.setIfInBounds k v) f)[i]? = f[i]? := by
  induction edits generalizing f with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨k,v⟩ := item
    obtain ⟨different,tail⟩ := List.forall_mem_cons.mp other
    simp only [List.foldl_cons,ih tail,Array.getElem?_setIfInBounds,if_neg different]

private theorem unpassed (other : i ∉ args) :
    (advance g s (.call name ts args ws) ok).frame[i]? = s.frame[i]? := by
  have fixed : retire g s.frame (.call name ts args ws) = s.frame := rfl
  simp only [advance,fixed,result]
  apply update_elsewhere
  intro e mem
  simp only [updates,callWrites,List.mem_filterMap] at mem
  obtain ⟨⟨slot,formal⟩,bound,saved⟩ := mem
  have : slot ∈ args := (List.of_mem_zip bound).1
  simp at saved
  obtain ⟨value,_,rfl⟩ := saved
  exact fun eq => other (eq ▸ this)

/-- At any reached call the actuals fit the declared frame. Unpassed slots
    preserve their state up to join weakening on either possible return.
    Window preflight can also return the entire original context. -/
theorem checked_call (accepted : check p root notes = .ok ()) (path : Reached p root notes q pc)
    (fetch : q.code[pc]? = some (.step (.call name ts args ws) yes no)) :
    let g := env p q.decl notes.plan
    ∃ s callee, notes.point q.decl.name pc = some s ∧ p.findProc? name = some callee ∧
      Application g callee.decl ts args ws ∧
      (∀ pair ∈ args.zip callee.decl.args, Formal g s.frame callee.decl args pair.1 pair.2) ∧
      (ws ≠ [] → Flows g notes no s) ∧
      ∀ ok : Bool, ok ∨ refuses g pc s (.call name ts args ws) →
        Found (notes.point q.decl.name (if ok then yes else no)) fun target =>
          ∀ i < g.slots.size, i ∉ args → Weakens (g.slot i)
            (s.frame[i]?.getD .vacant) (target.frame[i]?.getD .vacant) := by
  obtain ⟨_,_,_,s,atPC,_,_,here,_,localRule,next⟩ := reachable_typed (check_iff.mp accepted) path
  cases Option.some.inj (here.symm.trans fetch)
  cases localRule with
  | step types reads =>
    obtain ⟨callee,found,signature⟩ := types.1
    obtain ⟨_,called,actuals⟩ := reads.2.2.2
    cases Option.some.inj (found.symm.trans called)
    obtain ⟨proc,hit,rfl⟩ := Option.map_eq_some'.mp found
    refine ⟨s,proc,atPC,hit,signature,actuals,fun pre => (next _ _ (.preflight pre)).2,?_⟩
    intro ok allowed
    have edge : Next (env p q.decl notes.plan) pc s (.step (.call name ts args ws) yes no)
        (if ok then yes else no) (advance (env p q.decl notes.plan) s (.call name ts args ws) ok) := by
      cases ok with
      | false => exact .refusal (by simpa using allowed)
      | true => exact .success
    obtain ⟨_,target,loc,context,_⟩ := next _ _ edge
    refine ⟨target,loc,fun i bound kept => ?_⟩
    simpa only [unpassed kept] using context.2.2 i (List.mem_range.mpr bound)

/-- A reachable return meets its formal occupancy and origin requirements.
    Every local with no permission to forget has been transferred. -/
theorem checked_return (accepted : check p root notes = .ok ()) (path : Reached p root notes q pc)
    (fetch : q.code[pc]? = some (.ret ok)) :
    Found (notes.point q.decl.name pc) (fun s => Returns (env p q.decl notes.plan) s.frame ok) := by
  obtain ⟨_,_,_,s,atPC,_,_,here,_,localRule,_⟩ := reachable_typed (check_iff.mp accepted) path
  cases Option.some.inj (here.symm.trans fetch)
  cases localRule with | ret done => exact ⟨s,atPC,done⟩

private theorem ticket_affine (closed : Closed g.records notes.permissions)
    (valid : Boundary g notes) (index : i < g.slots.size) (ty : g.ty i = .destination t) :
    forgettable (g.slot i) = false := by
  have no : (g.slot i).derivedForget.isSome = false := by
    cases hit : (g.slot i).derivedForget.isSome with
    | false => rfl
    | true =>
      have member : g.slot i ∈ g.slots.toList := by simp [Env.slot,index]
      have duty : (.forget,g.ty i) ∈ declaredUses g :=
        List.mem_flatMap.mpr ⟨g.slot i,member,by simp [hit,Env.ty]⟩
      have granted := valid.2.1 _ duty
      obtain ⟨children,found,_⟩ := closed _ (Std.HashSet.mem_toList.mpr granted)
      change Requirements.Property.children g.records .forget (g.ty i) = some children at found
      rw [ty] at found
      cases found
  change (g.slot i).ty = .destination t at ty
  simp [forgettable,no,ty,Ty.isScalar]

/-- An admitted fill consumes a reservation from this exact view. No join
    can turn its vacant continuation into another live reservation. -/
theorem checked_fill (accepted : check p root notes = .ok ()) (path : Reached p root notes q pc)
    (fetch : q.code[pc]? = some (.step (.destination (.fill view ticket item)) yes no)) :
    ∃ a b, notes.point q.decl.name pc = some a ∧ notes.point q.decl.name yes = some b ∧
      a.frame[ticket]? = some (.borrowed view) ∧ b.frame[ticket]? = some .vacant := by
  let g := env p q.decl notes.plan
  have ok := check_iff.mp accepted
  obtain ⟨member,_,_,s,atPC,mask,_,here,_,valid,next⟩ := reachable_typed ok path
  cases Option.some.inj (here.symm.trans fetch)
  cases valid with
  | step types reads =>
    have held : s.frame[ticket]? = some (.borrowed view) := reads.2.2.2
    have bound : ticket < s.frame.size := (Array.getElem?_eq_some_iff.mp held).choose
    have size : s.frame.size = g.slots.size := mask.2.1
    have inFrame := size ▸ bound
    have ty : g.ty ticket = .destination (g.ty item) := types.1.2
    have affine := ticket_affine ok.permissions (ok.atProc q member).1 inFrame ty
    obtain ⟨_,target,loc,fits,_⟩ := next _ _ .success
    have weak := fits.2.2 ticket (List.mem_range.mpr inFrame)
    have wrote : (advance g s (.destination (.fill view ticket item)) true).frame[ticket]? = some .vacant := by
      change ((s.frame.setIfInBounds item .vacant).setIfInBounds ticket .vacant)[ticket]? = _
      simp [Array.getElem?_setIfInBounds,bound]
    rw [wrote] at weak
    have reaches : ticket < target.frame.size := by simpa [fits.2.1] using inFrame
    refine ⟨s,target,atPC,loc,held,?_⟩
    rcases weak with same | can | widened
    · simp [reaches] at same ⊢
      exact same.symm
    · simp [affine] at can
    · cases widened.1

end Vive.Core.Typing
