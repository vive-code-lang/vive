-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.State

/-! A projected pair takes the same kind of serial transition. Calls
prepare the same actuals and park related caller frames. Returning from
a nested invocation restores the actual positions on either exit. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine Visibility
variable {source : Scope} {p q : Checked} {workers : List Worker} {n : Nat}

private theorem at_return (at_ : f.proc.code[f.pc]? = some (.ret ok)) :
    advance graph policy f stack m = .ok (resume stack ok f.slots m) := by
  cases stack <;> simp only [advance,at_,resume,pure,Except.pure]

theorem Active.advance (table : ∀ name ∈ workers, Covered source p q workers name)
    (at_ : Active source p workers n f ks g ls) (ready : Ready source p workers n f ks ls policy m)
    (succeeds : (Machine.advance p policy f ks m).isOk ∨ Demand.held g) :
    Steps source p workers n policy (Machine.advance p policy f ks m) (Machine.advance q policy g ls m) := by
  cases at_ with
  | @pair params a b pc s t _ _ body local_ reached paired saved =>
    have agree := body.agrees paired
    obtain ⟨possible,along⟩ := ready _ saved
    obtain ⟨i,j,l,r,rule⟩ := body.sites local_ pc reached possible
    let f := Frame.mk a pc s
    let g := Frame.mk b pc t
    generalize kind : body.relation = rel at rule paired
    have related {pc s t} (h : rel pc s t) : body.relation pc s t := kind.symm ▸ h
    cases rule with
    | fault =>
      simp only [Machine.advance,l,r,pure,Except.pure]
      change Steps source p workers n policy (.ok (.stop _ (Machine.unwindStack ks (releaseSlots s m))))
        (.ok (.stop _ (Machine.unwindStack ls (releaseSlots t m))))
      rw [agree.unwind,saved.unwind_eq]
      exact .ok (.done rfl)
    | ret ok accept =>
      rw [at_return (f := f) l,at_return (f := g) r]
      obtain ⟨bit,params⟩ := Bool.and_eq_true_iff.mp accept
      have pub := agree.public_ (count := a.decl.args.length) (by simpa using params)
      exact .ok (saved.resume_eq (exits_at bit l) pub agree.size)
    | local_ step =>
      have both := step.step (policy := policy) (mem := m) (along .nil) paired
      rw [performed (f := f) l step.left,performed (f := g) r step.right]
      dsimp only [f,g]
      generalize lhs : perform i policy s m = x at both ⊢
      generalize rhs : perform j policy t m = y at both ⊢
      cases both with
      | error => exact .error
      | done slots =>
        have visited := reached.performed r rhs
        exact .ok (.next (.pair body local_ visited (related slots) saved))
    | @demanded y d no need shown removed forced =>
      have known : need.ready s := by
        cases succeeds with
        | inl success => exact need.origin l success
        | inr finish => exact (need.same (agree.live shown)).mpr (finish need forced)
      obtain ⟨v,clean,run⟩ := Capture.publish (policy := policy) (m := m) (d := d) known
      obtain ⟨_,typed⟩ := (along .nil).typed
      have same := agree.omit removed.1 removed.2.1 clean (inert_of_inactive (typed.slot d) removed.2.2)
      rw [performed (f := f) l need.ordinary,performed (f := g) r rfl]
      simp only [f,g,perform,run,Except.map,↓reduceIte]
      exact .ok (.next (.pair body local_ (reached.jump r) (related same) saved))
    | converged fork =>
      obtain ⟨_,_,step,rest,visible⟩ := fork.run l along agree
      rw [step,performed (f := g) r rfl]
      exact .ok (.later rest (.pair body local_ (reached.jump r) (related visible) saved))
    | @expanded i j plan safe reads matched =>
      have known := along .nil
      obtain ⟨_,slots⟩ := known.typed
      obtain ⟨out,ran⟩ := slots.runs (policy := policy) (mem := m) reads
      obtain ⟨entered,stack,_,actual,open_,path,replay⟩ := plan.replay (stack := ks) l slots.size.symm known ran
      let post := After.mk (if out.ok then plan.yes else plan.no) out.slots out.mem
      have done : perform (.step plan.action plan.yes plan.no) policy s m = .ok post := by
        simp only [perform,ran,post,Except.map]
      have both := matched.step (policy := policy) (mem := m) known agree
      rw [done] at both
      obtain ⟨_,target,frames⟩ := both.result
      have taken := perform_successor target
      have frames := replay.agree (safe post.pc taken) known frames
      rw [open_, performed (f := g) r matched.right, target]
      exact .ok (.later path (.pair body local_ (reached.performed r target) (related frames) saved))
    | @call ts xs _ w from_ into transfer resume =>
      obtain ⟨c,d,src,dst,⟨callee⟩⟩ := table w transfer.member
      have len := arity_eq transfer.count src
      have same := transfer.inputs (along .nil) agree
      simp only [Arm.ins] at l r
      simp only [Machine.advance,l,r,findProc,src,dst,same]
      cases prepared : prepareCall s xs from_.ws with
      | error _ => exact .error
      | ok result =>
        cases result with
        | none =>
          have legal := allows_preflight (p := p) (name := w.source) prepared
          have route : from_.no = into.no := transfer.route false legal
          rw [route]
          have kept := resume paired (fun _ _ => rfl) (fun _ _ => rfl) (agree.widen (transfer.next false))
          exact .ok (.next (.pair body local_ (reached.branch l r legal) (related kept) saved))
        | some values =>
          obtain ⟨inputs,parents⟩ := values
          by_cases foreign : c.decl.nativeLeaf.isSome
          · simp only [bind,Except.bind,←callee.leaf,foreign,↓reduceIte]
            exact .error
          · have internal : c.decl.nativeLeaf = none := by simpa using foreign
            simp only [bind,Except.bind,←callee.leaf,foreign,Bool.false_eq_true,↓reduceIte,pure,Except.pure]
            refine .ok (.next (.enter callee internal ?_))
            rw [len]
            refine .cons body local_ (agree.move _) transfer.actual ?_ (passing l transfer.input) saved
            intro ok can
            have allowed := allows_return (ws := from_.ws) src can
            exact ⟨transfer.route ok allowed,reached.branch l r allowed,fun h =>
              related (resume.restored paired (h.widen (transfer.next ok)))⟩

private theorem external_of (found : findProc p name = .ok c) (provider : c.decl.nativeLeaf = some leaf) :
    external p name := by
  simp [external,Provider.resolved found,provider]

private theorem Rule.called {instr : Instr} (site : instr = .step (.call name ts args ws) y z)
    (rp : Rule permit p proc target workers positions views pc rel i j) (one : (i = instr ∧ external p name) ∨ j = instr) :
    ∃ (w : Worker) (src dst : Arm), i = src.ins w.source ts args ∧ j = dst.ins w.name ts args ∧
      Resumes positions rel pc args dst ∧ Invocation p workers (positions pc) positions (views pc) w src dst ts args := by
  subst instr
  cases rp with
  | local_ same =>
    rcases one with ⟨rfl,_⟩|rfl
    · have := same.left; contradiction
    · have := same.right; contradiction
  | expanded plan _ _ step =>
    rcases one with ⟨hit,foreign⟩|rfl
    · cases hit
      have no : external p name = false := plan.internal
      simp only [no,Bool.false_eq_true] at foreign
    · have := step.right; contradiction
  | call w src dst valid resume =>
    rcases one with ⟨hit,_⟩|hit <;> simp only [Arm.ins] at hit <;> cases hit <;> exact ⟨w,src,dst,rfl,rfl,resume,valid⟩
  | demanded need _ _ _ => cases need <;> rcases one with ⟨h,_⟩|h <;> cases h
  | converged _ | ret _ _ | fault => rcases one with ⟨h,_⟩|h <;> cases h

private theorem Active.invocation (table : ∀ w ∈ workers, Covered source p q workers w)
    (active : Active source p workers n f ks g ls) (ready : Ready source p workers n f ks ls policy m)
    (hit : (f.proc.code[f.pc]? = some (.step (.call name ts args ws) y z) ∧ external p name) ∨
      g.proc.code[g.pc]? = some (.step (.call name ts args ws) y z)) :
    ∃ (w : Worker) (from_ into : Arm) (a b : CheckedProc),
      f.proc.code[f.pc]? = some (from_.ins w.source ts args) ∧
      g.proc.code[g.pc]? = some (into.ins w.name ts args) ∧
      prepareCall f.slots args from_.ws = prepareCall g.slots args into.ws ∧
      findProc p w.source = .ok a ∧ findProc q w.name = .ok b ∧ a.decl.nativeLeaf = b.decl.nativeLeaf ∧
      ∀ parents out, a.decl.nativeLeaf.isSome → Active source p workers n
        (Provider.resume f args parents from_.yes from_.no out) ks
        (Provider.resume g args parents into.yes into.no out) ls := by
  cases active with
  | @pair params a b pc s t _ _ body local_ reached paired saved =>
    have agree := body.agrees paired
    obtain ⟨possible,along⟩ := ready _ saved
    obtain ⟨i,j,l,r,rule⟩ := body.sites local_ pc reached possible
    simp only [l,r,Option.some.injEq] at hit
    obtain ⟨w,src,dst,rfl,rfl,restore,valid⟩ := rule.called rfl hit
    obtain ⟨c,d,left,right,⟨callee⟩⟩ := table w valid.member
    refine ⟨w,src,dst,c,d,l,r,(valid.inputs (along .nil) agree).symm,by simp only [findProc,left],
      by simp only [findProc,right],callee.leaf,?_⟩
    intro parents out native
    have can := allows_native (ok := out.ok) (ws := src.ws) left native
    have go := valid.route out.ok can
    dsimp only [Arm.dest] at go
    dsimp only [Provider.resume,Machine.Frame.save,Machine.Continuation.resume]
    rw [go]
    exact .pair body local_ (reached.branch l r can)
      (restore.restored paired (((agree.move _).restore valid.actual (fun _ _ => rfl)).widen (valid.next _))) saved

variable (table : ∀ name ∈ workers, Covered source p q workers name)
  (active : Active source p workers n f ks g ls) (ready : Ready source p workers n f ks ls policy m)

include table active ready

theorem forward (step : Provider.Step p policy oracle f ks m host next state) :
    ∃ other, Provider.Step q policy oracle g ls m host other state ∧ Related source p workers n policy next other := by
  cases step with
  | ordinary raw =>
    have both := active.advance (policy := policy) (m := m) table ready (.inl (by rw [raw]; rfl))
    rw [raw] at both
    generalize h : Machine.advance q policy g ls m = result at both
    cases both with | ok rel => exact ⟨_,.ordinary h,rel⟩
  | foreign call =>
    cases call with
    | dispatch site prep found native provider =>
      obtain ⟨w,from_,into,c,d,src,dst,same,left,right,leaf,resume⟩ := active.invocation table ready (.inl ⟨site,external_of found native⟩)
      simp only [Arm.ins] at src dst
      cases src.symm.trans site
      cases Except.ok.inj (left.symm.trans found)
      exact ⟨_,.foreign (.dispatch dst (same.symm.trans prep) right (leaf.symm.trans native) provider),
        .next (resume _ _ (by simp [native]))⟩

theorem backward (step : Provider.Step q policy oracle g ls m host next state) (held : Demand.held g) :
    ∃ other, Provider.Step p policy oracle f ks m host other state ∧ Related source p workers n policy other next := by
  cases step with
  | ordinary raw =>
    have both := active.advance (policy := policy) (m := m) table ready (.inr held)
    rw [raw] at both
    generalize h : Machine.advance p policy f ks m = result at both
    cases both with | ok rel => exact ⟨_,.ordinary h,rel⟩
  | foreign call =>
    cases call with
    | dispatch site prep found native provider =>
      obtain ⟨w,from_,into,c,d,src,dst,same,left,right,leaf,resume⟩ := active.invocation table ready (.inr site)
      simp only [Arm.ins] at src dst
      cases dst.symm.trans site
      cases Except.ok.inj (right.symm.trans found)
      exact ⟨_,.foreign (.dispatch src (same.trans prep) left (leaf.trans native) provider),
        .next (resume _ _ (by simp [leaf,native]))⟩

end Vive.Compiler.Optimization
