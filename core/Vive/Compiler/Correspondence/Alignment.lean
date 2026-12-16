-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Alignment.Refusal
import Vive.Compiler.Correspondence.Link

/-! Transport Reference executions across an alignment of reachable
    instructions, including nested calls and refusal edges. -/
namespace Vive.Compiler.Correspondence.Alignment
open Core Reference Reference.Machine Analysis.Reachable

private theorem prepend (steps : Nat)
    (done : Provider.Execution graph policy oracle ⟨q,skip q steps pc,s⟩ stack m state out final host) :
    Provider.Execution graph policy oracle ⟨q,pc,s⟩ stack m state out final host := by
  induction steps generalizing pc with
  | zero => exact done
  | succ k ih =>
    simp only [skip] at done
    split at done
    · rename_i dst h
      apply Provider.Execution.next _ (ih done)
      exact .ordinary (by simp [advance,h,pure,Except.pure])
    · exact done

/-- A continuation can use its refusal edge only when both corresponding
    callees visit a refusal return. Windows and providers are handled earlier. -/
inductive Stack (p q : Checked) (names : List String) :
    CheckedProc → CheckedProc → List Continuation → List Continuation → Prop
  | nil : Stack p q names a b [] []
  | push (priority : a.priorityGroupsAt i = b.priorityGroupsAt j) (yes : Site p q names a b y y')
      (no : canFail c d → Site p q names a b z z') (tail : Stack p q names a b ks ls) :
      Stack p q names c d
        (⟨⟨a,i,slots⟩,args,parents,y,z⟩::ks) (⟨⟨b,j,slots⟩,args,parents,y',z'⟩::ls)

private theorem Stack.unwind (saved : Stack p q names a b ks ls) (m : Memory) :
    Machine.unwindStack ks m = Machine.unwindStack ls m := by
  induction saved generalizing m with
  | nil => rfl
  | push priority _ _ _ ih =>
    simp only [Machine.unwindStack,List.foldl_cons,Continuation.unwinding,Machine.Frame.unwinding,CheckedProc.prioritiesAt,priority]
    exact ih _

inductive Related (p q : Checked) (names : List String) : Next → Next → Prop
  | stop (same : Link.outcome out = Link.outcome final) : Related p q names (.stop out m) (.stop final m)
  | next (site : Site p q names a b i j) (saved : Stack p q names a b ks ls) :
      Related p q names (.next ⟨a,i,slots⟩ ks m) (.next ⟨b,j,slots⟩ ls m)

private abbrev Matched (p q : Checked) (names : List String) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (instr : Option Instr) (b : CheckedProc) (j : Nat) (slots : Slots)
    (ls : List Continuation) (m : Memory) (start : σ) (left : Next) (host : σ) :=
  ((∃ k, instr = some (.jump k)) ∧ host = start ∧ Related p q names left (.next ⟨b,j,slots⟩ ls m)) ∨
    ∃ right, Provider.Step q policy oracle ⟨b,head b j,slots⟩ ls m start right host ∧ Related p q names left right

private theorem matched (lookup : ∀ n ∈ names, Covered p q names n)
    (site : Site p q names a b i j) (stack : Stack p q names a b ks ls)
    (ran : Provider.Step p policy oracle ⟨a,i,s⟩ ks m start left host) :
    Matched p q names policy oracle a.code[i]? b j s ls m start left host := by
  cases ran with
  | foreign call =>
    cases call with
    | dispatch fetch prepared resolved native observed =>
      dsimp only at fetch
      obtain ⟨l,r,hit,yes,no⟩ := site.step fetch
      obtain ⟨c,d,h,h',same⟩ := lookup _ (site.calls fetch)
      simp only [findProc,h,Except.ok.injEq] at resolved
      subst c
      have target := same.header.2.1.symm.trans native
      refine .inr ⟨_,.foreign (.dispatch hit prepared (by simp only [findProc,h']) target observed),?_⟩
      apply Related.next _ stack
      split
      · exact yes
      · exact no (foreign h native)
  | ordinary ran =>
    cases h : a.code[i]? with
    | none => simp [advance,h,throw] at ran
    | some ins =>
      cases ins with
      | jump dst =>
        simp only [advance,h,pure,Except.pure,Except.ok.injEq] at ran
        subst left
        exact .inl ⟨⟨dst,rfl⟩,rfl,.next (site.jump h) stack⟩
      | fault =>
        have hit := site.exit h (.inl rfl)
        simp only [advance,h,pure,Except.pure,Except.ok.injEq] at ran
        subst left
        apply Or.inr
        refine ⟨_,.ordinary (by simp only [advance,hit,pure,Except.pure];rfl),?_⟩
        change Related p q names (.stop _ (Machine.unwindStack ks _)) (.stop _ (Machine.unwindStack ls _))
        rw [stack.unwind]
        simp only [Machine.Frame.unwinding,CheckedProc.prioritiesAt,site.faultPriority h]
        exact .stop rfl
      | ret ok =>
        have hit := site.exit h (.inr ⟨ok,rfl⟩)
        cases stack with
        | nil =>
          simp only [advance,h,pure,Except.pure,Except.ok.injEq] at ran
          subst left
          exact .inr ⟨_, .ordinary (by simp only [advance,hit,pure,Except.pure]),.stop rfl⟩
        | push _ yes no tail =>
          simp only [advance,h,pure,Except.pure,Except.ok.injEq] at ran
          subst left
          refine .inr ⟨_,.ordinary (by simp only [advance,hit,pure,Except.pure];rfl),.next ?_ tail⟩
          cases ok
          · exact no ⟨Array.mem_of_getElem? h,Array.mem_of_getElem? hit⟩
          · exact yes
      | step op y z =>
        obtain ⟨l,r,hit,yes,no⟩ := site.step h
        let ordinary := fun (d : CheckedProc) (ks : List Continuation) (y z : Nat) => do
          let e ← runOp policy s m op
          return Next.next ⟨d,if e.ok then y else z,e.slots⟩ ks e.mem
        have primitive (run : ordinary a ks y z = .ok left)
            (action : advance q policy ⟨b,head b j,s⟩ ls m = ordinary b ls l r) :
            Matched p q names policy oracle (some (.step op y z)) b j s ls m start left start := by
          obtain ⟨e,raw,done⟩ := Result.bind_ok run
          cases done
          refine .inr ⟨_,.ordinary (by rw [action];simp only [ordinary,raw,bind,Except.bind,pure,Except.pure];rfl),.next ?_ stack⟩
          cases edge : e.ok
          · exact no (refused raw edge)
          · exact yes
        cases op <;> try exact primitive (by simpa only [advance,h] using ran) (by simp only [advance,hit]; rfl)
        case call n ts args windows =>
          obtain ⟨c,d,lhs,rhs,pair⟩ := lookup _ (site.calls h)
          simp only [advance,h] at ran
          obtain ⟨input,prepared,step⟩ := Result.bind_ok ran
          cases input with
          | none =>
            cases step
            refine .inr ⟨_,.ordinary ?_,.next (no (preflight prepared)) stack⟩
            simp [advance,hit,prepared,bind,Except.bind,pure,Except.pure]
          | some vals =>
            obtain ⟨inputs,parents⟩ := vals
            simp only [findProc,lhs,bind,Except.bind] at step
            by_cases local_ : c.decl.nativeLeaf = none
            · simp only [local_,Option.isSome_none,Bool.false_eq_true,↓reduceIte,pure,Except.pure,
                Except.ok.injEq] at step
              subst left
              have internal := pair.header.2.1.symm.trans local_
              refine .inr ⟨_,.ordinary (by
                simp only [advance,hit,prepared,findProc,rhs,internal,Option.isSome_none,
                  bind,Except.bind,pure,Except.pure,Bool.false_eq_true,↓reduceIte]
                rfl),?_⟩
              unfold frame
              rw [Link.entrySlots_eq pair.header.1 inputs]
              exact .next (pair.enter local_) (.push (site.priority h) yes (fun may => no (may.refusal lhs rhs)) stack)
            · simp [Option.isSome_iff_ne_none,local_,throw] at step

/-- Only an unconditional jump can disappear. Every other step performs
    a corresponding step after the intervening jumps on the right. -/
theorem Site.advance (site : Site p q names a b i j)
    (lookup : ∀ n ∈ names, Covered p q names n) (stack : Stack p q names a b ks ls)
    (ran : Provider.Step p policy oracle ⟨a,i,s⟩ ks m start left host)
    (action : ∀ dst, a.code[i]? ≠ some (.jump dst)) :
    ∃ right, Provider.Step q policy oracle ⟨b,head b j,s⟩ ls m start right host ∧
      Related p q names left right := by
  rcases matched lookup site stack ran with ⟨⟨k,hit⟩,_⟩ | result
  · exact (action k hit).elim
  · exact result

private theorem simulate (lookup : ∀ n ∈ names, Covered p q names n)
    (actual : Provider.Execution p policy oracle f ks m start result final host)
    (aligned : Site p q names f.proc b f.pc j) (stack : Stack p q names f.proc b ks ls) :
    ∃ r, Provider.Execution q policy oracle ⟨b,j,f.slots⟩ ls m start r final host ∧
      Link.outcome result = Link.outcome r := by
  induction actual generalizing b j ls with
  | stop last =>
    rcases matched lookup aligned stack last with ⟨_,_,bad⟩ | ⟨_,other,same⟩
    · cases bad
    · cases same with
      | stop eq => exact ⟨_,prepend _ (.stop other),eq⟩
  | next first _ ih =>
    rcases matched lookup aligned stack first with ⟨_,rfl,same⟩ | ⟨_,other,same⟩
    · cases same with
      | next site tail => exact ih site tail
    · cases same with
      | next site tail =>
        obtain ⟨answer,rest,eq⟩ := ih site tail
        exact ⟨answer,prepend _ (.next other rest),eq⟩

/-- Each ordinary return or unwound fault corresponds to a run at the same
    initial and final memories and external states. The oracle may record the
    full call trace. Pure control transfers can cost different amounts of fuel. -/
theorem Certificate.run (cert : Certificate p q root)
    (before : p.findProc? root = some a) (after : q.findProc? root = some b)
    (local_ : a.decl.nativeLeaf = none)
    (actual : Provider.Execution p policy oracle (frame a args) [] m start answer final host) :
    ∃ r, Provider.Execution q policy oracle (frame b args) [] m start r final host ∧
      Link.outcome answer = Link.outcome r := by
  have h := cert.rootBody before after
  unfold frame
  rw [←Link.entrySlots_eq h.header.1]
  exact simulate cert.lookup actual (h.enter local_) .nil

/-- Opposite alignments preserve observations in both directions. -/
theorem Certificate.sameRuns (forward : Certificate p q root) (backward : Certificate q p root)
    (before : p.findProc? root = some a) (after : q.findProc? root = some b)
    (local_ : (q.findProc? root).any (·.decl.nativeLeaf.isNone)) :
    Link.SameRuns p q a b policy oracle args m start final host out := by
  simp only [after,Option.any_some,Option.isNone_iff_eq_none] at local_
  have same := (forward.rootBody before after).header.2.1
  constructor <;> rintro ⟨_,e,seen⟩
  · obtain ⟨r,ran,eq⟩ := forward.run before after (same.trans local_) e
    exact ⟨r,ran,eq.symm.trans seen⟩
  · obtain ⟨r,ran,eq⟩ := backward.run after before local_ e
    exact ⟨r,ran,eq.symm.trans seen⟩

theorem Certificate.execute (cert : Certificate p q root)
    (before : p.findProc? root = some a) (after : q.findProc? root = some b)
    (local_ : a.decl.nativeLeaf = none)
    (actual : exec p policy fuel (frame a args) [] m = .ok (answer,final)) :
    ∃ count other, exec q policy count (frame b args) [] m = .ok (other,final) ∧
      Link.outcome answer = Link.outcome other := by
  obtain ⟨_,run,same⟩ := cert.run before after local_
    (Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) actual)
  obtain ⟨_,n,h⟩ := run.closed
  exact ⟨n,_,h,same⟩

end Vive.Compiler.Correspondence.Alignment
