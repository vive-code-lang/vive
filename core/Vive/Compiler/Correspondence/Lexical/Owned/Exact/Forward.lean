-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Response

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

private theorem Running.replace {s : Slots} {x y : Nat} (_past : Running ctx q args pc s m h prior)
    (diff : x ≠ y) (result : Marked.Exchange.replace i s[x]! s[y]! = some reply) :
    ∃ out, runOp ctx.policy s m (.exchange x (.lit i) y) = .ok out ∧ Marked.Exchange.item i x y s out = reply ∧ out.mem = m :=
  Marked.Exchange.run_of_replace diff result

theorem Family.forwardTree (family : Family prog g) {run : Evaluation prog ctx name args log m h ok out n k}
    (info : Records run tree) (member : Member prog g name q) (past : Running ctx q args pc s m h prior)
    (seen : log = prog.history prior) :
    RealizedTree prog name ctx q pc s m h ok out n k tree := by
  induction info generalizing q pc s prior with
  | external none_ _ =>
    have h := member.retained
    rw [none_] at h
    contradiction
  | done signal =>
    rw [seen] at signal
    obtain ⟨_,_,_,last,path⟩ := member.locatePath family.aligned past signal
    cases last with
    | ret fetch => exact ⟨_,_,path.prepend (Detailed.ret fetch),rfl,rfl⟩
  | item signal eq _ ih =>
    rw [seen] at signal
    obtain ⟨_,_,here,last,path⟩ := member.locatePath family.aligned past signal
    cases last with
    | item fetch diff =>
      obtain ⟨out,ran,values,same⟩ := here.replace diff eq
      have step := here.step fetch ran
      rw [same] at step
      obtain ⟨raw,_,next,output,vis⟩ := ih member step
        (by simp [seen,Marked.effects,Marked.interactions,Marked.items,Marked.releases,Marked.releaseAt,←values])
      rw [←same] at next
      refine ⟨raw,_,path.prepend (Detailed.operation fetch ran next),output,?_⟩
      simp [Marked.effects,Marked.interactions,Marked.items,Marked.releases,Marked.releaseAt,same,←values,vis]
  | text signal eq _ ih =>
    rw [seen] at signal
    obtain ⟨_,_,here,last,path⟩ := member.locatePath family.aligned past signal
    cases last with
    | text fetch =>
      have ran := Marked.compareTextRun (policy := ctx.policy) eq
      obtain ⟨raw,_,next,output,vis⟩ := ih member (here.step fetch ran)
        (by simp [seen,Marked.effects,Marked.interactions,Marked.releases,Marked.releaseAt])
      refine ⟨raw,_,path.prepend (Detailed.operation fetch ran next),output,?_⟩
      simp [Marked.effects,Marked.interactions,Marked.releases,Marked.releaseAt,vis]
  | release signal _ ih =>
    rw [seen] at signal
    obtain ⟨_,_,here,last,path⟩ := member.locatePath family.aligned past signal
    cases last with
    | release fetch ran _ _ event effect =>
      have step := here.step fetch ran
      rw [effect] at step
      obtain ⟨raw,_,next,output,vis⟩ := ih member step (by simp [seen,event])
      rw [←effect] at next
      refine ⟨raw,_,path.prepend (Detailed.operation fetch ran next),output,?_⟩
      simp [event,effect,vis]
  | call signal sub _ next rest =>
    rw [seen] at signal
    obtain ⟨_,_,here,last,path⟩ := member.locatePath family.aligned past signal
    cases last with
    | call fetch prep found =>
      obtain ⟨_,_,reply,same,nested⟩ := family.suppliesTree found sub
        (fun mem => next mem (here.child fetch prep found mem.internal) rfl)
      obtain ⟨raw,_,tail,out,equal⟩ := rest member (reply.resumed here fetch prep) (by simp [seen,same])
      exact ⟨raw,_,path.prepend (reply.follow fetch prep tail),out,by simp [same,nested,equal]⟩

theorem Family.forwardAt (family : Family prog g) (run : Evaluation prog ctx name args log m h ok out n k)
    (member : Member prog g name q) (past : Running ctx q args pc s m h prior) (seen : log = prog.history prior) :
    Realized prog name ctx q pc s m h ok out n k := by
  obtain ⟨_,tree⟩ := run.records
  obtain ⟨raw,_,trail,same,_⟩ := family.forwardTree tree member past seen
  exact ⟨_,raw,trail.history,same⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
