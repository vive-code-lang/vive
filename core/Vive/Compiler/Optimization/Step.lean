-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.State

/-! A projected pair takes the same kind of serial transition. Calls
prepare the same actuals and park related caller frames. Returning from
a nested invocation restores the actual positions on either exit. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine Visibility
variable {source : Program} {p q : Checked} {workers : List Worker} {n : Nat}

private theorem arity_eq (valid : Arity p name args) (found : p.findProc? name = some proc) :
    proc.decl.args.length = args.length := by
  simpa only [Arity,found,Option.any_some,beq_iff_eq] using valid

theorem actuals (valid : exposed m (.call name ts args ws)) : ∀ i ∈ args, m i = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1

private theorem at_return (at_ : f.proc.code[f.pc]? = some (.ret ok)) :
    advance graph policy f stack m = .ok (resume stack ok f.slots m) := by
  cases stack <;> simp only [advance,at_,resume,pure,Except.pure]

theorem Active.advance (table : ∀ name ∈ workers, Covered source p q workers name)
    (at_ : Active source p workers n f ks g ls) (ready : Ready source p workers n f ks ls) :
    Steps source p workers n policy (Machine.advance p policy f ks m) (Machine.advance q policy g ls m) := by
  cases at_ with
  | @pair params a b pc s _ _ body local_ reached clean saved =>
    obtain ⟨i,j,l,r,rule⟩ := body.sites local_ pc reached
    let f := Frame.mk a pc s
    let g := Frame.mk b pc (erase body.mask s)
    cases rule with
    | fault =>
      simp only [Machine.advance,l,r,pure,Except.pure]
      change Steps source p workers n policy (.ok (.stop _ (ks.foldl unwind (s.foldr dispose m))))
        (.ok (.stop _ (ls.foldl unwind ((erase body.mask s).foldr dispose m))))
      rw [clean.unwind,saved.unwind_eq]
      exact .ok (.done rfl)
    | ret ok =>
      rw [at_return (f := f) l,at_return (f := g) r]
      exact .ok (saved.resume_eq body.private_.output (size.symm))
    | local_ step =>
      have known := ready _ saved
      have same := step.step (policy := policy) (mem := m) known clean
      rw [performed (f := f) l step.left,performed (f := g) r step.right]
      dsimp only [f,g]
      cases raw : perform i policy s m with
      | error e =>
        rw [raw] at same
        rw [same]
        exact .error
      | ok out =>
        rw [raw] at same
        have target : perform j policy (erase body.mask s) m = .ok (out.visible body.mask) := same
        rw [target]
        have visit := reached.performed r target
        exact .ok (.next (.pair body local_ visit (step.clean known clean raw) saved))
    | @inlined name args y z j plan reads matched =>
      have known := ready _ saved
      obtain ⟨_,slots⟩ := known.typed
      obtain ⟨out,ran⟩ := slots.runs (policy := policy) (mem := m) reads
      obtain ⟨entered,stack,open_,path⟩ := plan.expand (f := f) (stack := ks) slots.size.symm l ran
      let post := After.mk (if out.ok then y else z) out.slots out.mem
      have done : perform (.step plan.action y z) policy s m = .ok post := by
        simp only [perform,ran,post,Except.map]
      have same := matched.step (policy := policy) (mem := m) known clean
      rw [done] at same
      have target : perform j policy (erase body.mask s) m = .ok (post.visible body.mask) := same
      rw [open_, performed (f := g) r matched.right, target]
      exact .ok (.later path (.pair body local_ (reached.performed r target) (matched.clean known clean done) saved))
    | @call ts xs ws yes no w member visible fits entered =>
      obtain ⟨c,d,src,dst,⟨callee⟩⟩ := table w member
      have len := arity_eq fits src
      have same : prepareCall (erase body.mask s) xs ws = prepareCall s xs ws := call visible
      simp only [Machine.advance,l,r,findProc,src,dst,same]
      cases prepared : prepareCall s xs ws with
      | error _ => exact .error
      | ok result =>
        cases result with
        | none => exact .ok (.next (.pair body local_ (reached.branch r false) clean saved))
        | some values =>
          obtain ⟨inputs,parents⟩ := values
          by_cases foreign : c.decl.nativeLeaf.isSome
          · simp only [bind,Except.bind,←callee.leaf,foreign,↓reduceIte]
            exact .error
          · have internal : c.decl.nativeLeaf = none := by simpa using foreign
            simp only [bind,Except.bind,←callee.leaf,foreign,Bool.false_eq_true,↓reduceIte,pure,Except.pure]
            unfold erase
            rw [←move]
            refine .ok (.next (.enter callee internal ?_ ((prepare_size prepared).trans len.symm)))
            rw [len]
            exact .cons body local_ (clean.move _) (actuals visible) (reached.branch r) (passing l entered) saved

private def external (p : Checked) (name : String) := (p.findProc? name).any (·.decl.nativeLeaf.isSome)

private theorem external_of (found : findProc p name = .ok c) (provider : c.decl.nativeLeaf = some leaf) :
    external p name := by
  simp [external,Provider.resolved found,provider]

private theorem Rule.called {instr : Instr} (site : instr = .step (.call name ts args ws) y z)
    (rp : Rule p workers m shape i j) (one : (i = instr ∧ external p name) ∨ j = instr) :
    ∃ w ∈ workers, i = .step (.call w.source ts args ws) y z ∧ j = .step (.call w.name ts args ws) y z ∧
      exposed m (.call w.source ts args ws) := by
  subst instr
  cases rp with
  | local_ same =>
    rcases one with ⟨rfl,_⟩|rfl
    · have := same.left; contradiction
    · have := same.right; contradiction
  | inlined plan _ step =>
    rcases one with ⟨hit,foreign⟩|rfl
    · cases hit
      simp only [external,plan.resolved,plan.local_,Option.any_some] at foreign
      contradiction
    · have := step.right; contradiction
  | call w mem visible _ _ =>
    rcases one with ⟨hit,_⟩|hit <;> cases hit <;> exact ⟨w,mem,rfl,rfl,visible⟩
  | ret _ | fault => rcases one with ⟨h,_⟩|h <;> cases h

private theorem Active.invocation (table : ∀ w ∈ workers, Covered source p q workers w)
    (active : Active source p workers n f ks g ls)
    (hit : (f.proc.code[f.pc]? = some (.step (.call name ts args ws) y z) ∧ external p name) ∨
      g.proc.code[g.pc]? = some (.step (.call name ts args ws) y z)) :
    ∃ w : Worker, f.proc.code[f.pc]? = some (.step (.call w.source ts args ws) y z) ∧
      g.proc.code[g.pc]? = some (.step (.call w.name ts args ws) y z) ∧
      prepareCall f.slots args ws = prepareCall g.slots args ws ∧
      (∃ a b, findProc p w.source = .ok a ∧ findProc q w.name = .ok b ∧ a.decl.nativeLeaf = b.decl.nativeLeaf) ∧
      ∀ parents out, Active source p workers n
        (Provider.resume f args parents y z out) ks (Provider.resume g args parents y z out) ls := by
  cases active with
  | @pair params a b pc s _ _ body local_ reached clean saved =>
    obtain ⟨i,j,l,r,rule⟩ := body.sites local_ pc reached
    simp only [l,r,Option.some.injEq] at hit
    obtain ⟨w,member,rfl,rfl,valid⟩ := rule.called rfl hit
    obtain ⟨c,d,src,dst,⟨callee⟩⟩ := table w member
    refine ⟨w,l,r,(call valid).symm,⟨c,d,by simp only [findProc,src],by simp only [findProc,dst],callee.leaf⟩,?_⟩
    intro parents out
    dsimp only [Provider.resume,erase]
    rw [←move, ←restore (actuals valid) (fun _ _ => rfl)]
    exact .pair body local_ (reached.branch r _) ((clean.move _).restore (actuals valid)) saved

variable (table : ∀ name ∈ workers, Covered source p q workers name)
  (active : Active source p workers n f ks g ls) (ready : Ready source p workers n f ks ls)

include table active ready

theorem forward (step : Provider.Step p policy oracle f ks m host next state) :
    ∃ other, Provider.Step q policy oracle g ls m host other state ∧ Related source p workers n policy next other := by
  cases step with
  | ordinary raw =>
    have both := active.advance (policy := policy) (m := m) table ready
    rw [raw] at both
    generalize h : Machine.advance q policy g ls m = result at both
    cases both with | ok rel => exact ⟨_,.ordinary h,rel⟩
  | foreign call =>
    cases call with
    | dispatch site prep found native provider =>
      obtain ⟨w,src,dst,same,⟨_,_,left,right,leaf⟩,resume⟩ := active.invocation table (.inl ⟨site,external_of found native⟩)
      cases src.symm.trans site
      cases Except.ok.inj (left.symm.trans found)
      exact ⟨_,.foreign (.dispatch dst (same.symm.trans prep) right (leaf.symm.trans native) provider),
        .next (resume _ _)⟩

theorem backward (step : Provider.Step q policy oracle g ls m host next state) :
    ∃ other, Provider.Step p policy oracle f ks m host other state ∧ Related source p workers n policy other next := by
  cases step with
  | ordinary raw =>
    have both := active.advance (policy := policy) (m := m) table ready
    rw [raw] at both
    generalize h : Machine.advance p policy f ks m = result at both
    cases both with | ok rel => exact ⟨_,.ordinary h,rel⟩
  | foreign call =>
    cases call with
    | dispatch site prep found native provider =>
      obtain ⟨w,src,dst,same,⟨_,_,left,right,leaf⟩,resume⟩ := active.invocation table (.inr site)
      cases dst.symm.trans site
      cases Except.ok.inj (right.symm.trans found)
      exact ⟨_,.foreign (.dispatch src (same.trans prep) left (leaf.trans native) provider),
        .next (resume _ _)⟩

end Vive.Compiler.Optimization
