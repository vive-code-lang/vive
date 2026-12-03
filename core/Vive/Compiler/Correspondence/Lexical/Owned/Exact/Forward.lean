-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Backward

/-!
# Reconstructing the selected worker execution

The source determines the next action from earlier public replies.
Progress to a physical action and validation of that action determine
the same destination and the same full input vector. For a helper,
apply the induction hypothesis to its lexical execution. Install
its actual reply in the caller, projecting the public part for the
remaining source derivation.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference
variable {g : Checked} {ctx : Session g σ} {prog : Program}

def Realized (prog : Program) (name : String) (ctx : Session g σ) (q : CheckedProc) (pc : Nat)
    (s : Slots) (m : Memory) (h : σ) (ok : Bool) (out : Slots) (n : Memory) (k : σ) :=
  ∃ trace slots, Marked.History g ctx.policy ctx.oracle q pc s m h trace ok slots n k ∧ prog.publicSlots name slots = out

private theorem Member.retained (member : Member prog g name q) : (prog.definition name).isSome := by
  cases src : prog.definition name
  · have := member.authored
    simp [Program.plan,Program.scripts,src] at this
  · rfl

private theorem Runs.provider (source : prog.definition name = none)
    (eval : Runs prog supply name args prior m h ok out n k) : supply name args m h ok out n k := by
  cases eval with
  | external _ h => exact h
  | done signal | call signal _ _ | release signal _ | text signal _ _ | item signal _ _ =>
    simp [Program.Next,Program.plan,Program.scripts,source] at signal

private theorem Family.supplies (family : Family prog g) (found : Machine.findProc g name = .ok q)
    (eval : Evaluation prog ctx name args [] m h ok out n k)
    (source : Member prog g name q → Realized prog name ctx q 0 (entrySlots q args) m h ok out n k) :
    prog.environment ctx name args m h ok out n k := by
  cases local_ : prog.definition name with
  | none => exact Runs.provider local_ eval
  | some c =>
    obtain ⟨member⟩ := family.local_ found (by simp [local_])
    obtain ⟨_,_,run,result⟩ := source member
    exact ⟨_,.worker found member.internal run.execution,result⟩

private theorem Running.replace {s : Slots} {x y : Nat} (_past : Running ctx q args pc s m h prior)
    (diff : x ≠ y) (result : Marked.Exchange.replace i s[x]! s[y]! = some reply) :
    ∃ out, runOp ctx.policy s m (.exchange x (.lit i) y) = .ok out ∧ Marked.Exchange.item i x y s out = reply ∧ out.mem = m :=
  Marked.Exchange.run_of_replace diff result

theorem Family.forwardAt (family : Family prog g) (run : Evaluation prog ctx name args log m h ok out n k)
    (member : Member prog g name q) (past : Running ctx q args pc s m h prior) (seen : log = prog.history prior) :
    Realized prog name ctx q pc s m h ok out n k := by
  induction run generalizing q pc s prior with
  | external none_ _ =>
    have := member.retained
    simp [none_] at this
  | done signal =>
    rw [seen] at signal
    obtain ⟨j,t,_,last,more⟩ := member.locate family.aligned past signal
    cases last with
    | ret fetch => exact ⟨[],t,more (.ret fetch),rfl⟩
  | item signal eq _ ih =>
    rw [seen] at signal
    obtain ⟨j,t,here,last,more⟩ := member.locate family.aligned past signal
    cases last with
    | item fetch diff =>
      obtain ⟨out,ran,values,same⟩ := here.replace diff eq
      have step := here.step fetch ran
      rw [same] at step
      obtain ⟨_,raw,next,output⟩ := ih member step
        (by simp [seen,Marked.effects,Marked.interactions,Marked.items,Marked.releases,Marked.releaseAt,←values])
      rw [←same] at next
      exact ⟨_,raw,more (.op fetch ran next),output⟩
  | text signal eq _ ih =>
    rw [seen] at signal
    obtain ⟨j,t,here,last,more⟩ := member.locate family.aligned past signal
    cases last with
    | text fetch =>
      have ran := Marked.compareTextRun (policy := ctx.policy) eq
      obtain ⟨_,raw,next,output⟩ := ih member (here.step fetch ran)
        (by simp [seen,Marked.effects,Marked.interactions,Marked.releases,Marked.releaseAt])
      exact ⟨_,raw,more (.op fetch ran next),output⟩
  | release signal _ ih =>
    rw [seen] at signal
    obtain ⟨j,t,here,at_,more⟩ := member.locate family.aligned past signal
    cases at_ with
    | release fetch ran _ _ event effect =>
      have after := here.step fetch ran
      rw [effect] at after
      obtain ⟨events,raw,next,output⟩ := ih member after (by simp [seen,event])
      rw [←effect] at next
      exact ⟨_,raw,more (.op fetch ran next),output⟩
  | call signal eval _ next rest =>
    rw [seen] at signal
    obtain ⟨j,t,here,at_,more⟩ := member.locate family.aligned past signal
    cases at_ with
    | call fetch prep found =>
      obtain ⟨raw,reply,same⟩ := family.supplies found eval (fun mem => next mem (here.child fetch prep found mem.internal) rfl)
      change prog.publicSlots _ raw = _ at same
      cases reply with
      | worker target local_ ran =>
        obtain ⟨_,child⟩ := Marked.History.ofExecution ran
        have after := here.call fetch prep target local_ child
        obtain ⟨_,slots,tail,out⟩ := rest member after (by simp [seen,same])
        exact ⟨_,slots,more (.call fetch prep target local_ child tail),out⟩
      | native target leaf reply =>
        have after := here.native fetch prep target leaf reply
        obtain ⟨_,slots,tail,out⟩ := rest member after (by simp [seen,same])
        exact ⟨_,slots,more (.native fetch prep target leaf reply tail),out⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
