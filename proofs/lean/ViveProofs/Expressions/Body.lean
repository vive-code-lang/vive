-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Tree
import ViveProofs.Expressions.Inputs

/-! Evaluate an authored straight-line word procedure in an environment
    indexed by source names. Each binding takes effect after its right-hand
    side succeeds, and an ordinary refusal ends the whole procedure. -/
namespace ViveProofs.Expressions
open Vive.Core Vive.Core.Reference Vive.Compiler.Correspondence
open Framed (Statement)

inductive WordBlock (c : Expression.Source) : List Statement → Prop where
  | ret (value : WordTree c e) : WordBlock c [.returnValues true [e]]
  | assign (value : WordTree c e) (tail : WordBlock c more) : WordBlock c (.assign n introduced e :: more)

def put (vars : Variables) (name : String) (w : UInt64) : Variables :=
  fun n => if n = name then w else vars n

/-- Each expression observes the last value bound to each name. -/
def evalBlock (op : Operator) (wrap : Bool) (vars : Variables) : List Statement → Option UInt64
  | [.returnValues true [e]] => eval op wrap vars e
  | .assign n _ e :: more => do
    let w ← eval op wrap vars e
    evalBlock op wrap (put vars n.text w) more
  | _ => none

private theorem Binds.put (binds : Binds st env vars) (found : Arithmetic.Holds env sym w) :
    Binds {st with vars := st.vars.insert name sym} env (put vars name w) := by
  intro n t hit
  simp only [Std.HashMap.getElem?_insert] at hit
  by_cases same : n = name
  · subst n
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hit
    subst t
    simpa [Expressions.put] using found
  · simpa [Expressions.put,same] using binds (by simpa [Ne.symm same] using hit)

theorem block_of_tree (tree : TreeSound op) (body : WordBlock c stmts)
    (built : (Expression.statements c stmts).run s = .ok (sym,st)) :
    ∃ actions, st.actions.toList = s.actions.toList ++ actions ∧ actions.all Action.pure = true ∧
      ∀ {env vars}, env.size = s.actions.size + 1 → Binds s env vars →
        Simulates env st actions sym (evalBlock op c.wrapping vars stmts) := by
  induction body generalizing s sym st with
  | ret e =>
    rw [Expression.statements] at built
    obtain ⟨actions, emitted, run⟩ := tree e built
    exact ⟨actions, emitted.actionsEq, emitted.pure, run⟩
  | assign e b ih =>
    rw [Expression.statements] at built
    simp only [StateT.run_bind] at built
    obtain ⟨⟨x,t⟩, first, rest⟩ := Result.bind_ok built
    obtain ⟨a, emitted, run⟩ := tree e first
    obtain ⟨b, appended, pure_, next⟩ := ih rest
    refine ⟨a ++ b, ?_, by simp [emitted.pure, pure_], ?_⟩
    · rw [appended, ← List.append_assoc, ← emitted.actionsEq]
    · intro env vars size binds
      rw [evalBlock]
      exact Simulates.bind (run size binds) fun adv val =>
        next adv.size (Binds.put (Binds.emitted binds emitted adv) val)

private theorem Simulates.complete (sim : Simulates env st actions sym result)
    (ran : Evaluation p policy sym actions env m ok out final) :
    ok = result.isSome ∧ out = result.map Value.word ∧ final = m := by
  have done_ := sim (rest := []) (show Evaluation p policy sym (actions ++ []) env m ok out final by simpa using ran)
  cases result with
  | none => exact done_
  | some w =>
    obtain ⟨last, _, bound, end_⟩ := done_
    cases end_ with
    | done found => exact ⟨rfl, Option.some.inj (found.symm.trans bound), rfl⟩

/-- Evaluate the original block, resolving parameter names against the supplied arguments. -/
def result (op : Operator) (c : Expression.Source) (args : Slots) :=
  evalBlock op c.wrapping (variables c args) c.body

/-- A certified straight-line word procedure terminates for every input. Its ordinary
    exit and public answer agree with evaluation of the authored statements. -/
theorem procedure_of_tree (tree : TreeSound op) (cert : Expression.Certificate c q)
    (fragment : WordBlock c c.body)
    (count : args.size = c.params.size + 1) (words : Words c.params.size args)
    (fresh : args[c.params.size]? = some none) :
    let answer := result op c args
    ∃ cost out, (∀ k, Machine.exec p policy (k + cost) (Machine.frame q args) [] m =
      .ok (.returned answer.isSome out, m)) ∧
      out[c.params.size]! = answer.map Value.word := by
  obtain ⟨sym,st,built,eq⟩ := extract cert.authored
  obtain ⟨actions,emitted,pure_,correct⟩ := block_of_tree tree fragment built
  simp [initial] at emitted
  rw [emitted] at eq
  have pureBlock : cert.body.actions.all Action.pure = true := by simp [eq,pure_]
  obtain ⟨cost,ok,out,run,_⟩ := cert.progress (p := p) (policy := policy) (m := m)
    pureBlock count words fresh
  have observed := cert.trace.realizes rfl (Models.entry cert.vacant count fresh) (Run.of_exec (run 0))
  have eval_ := observed.callFree fun n xs inside => Bool.noConfusion (List.all_eq_true.mp pureBlock _ inside)
  rw [eq] at eval_
  obtain ⟨success,value,_⟩ := Simulates.complete (correct rfl (parameterBindings words)) eval_
  rw [success] at run
  exact ⟨cost,out,run,value⟩

end ViveProofs.Expressions
