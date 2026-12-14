-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Call

/-! On preflight refusal the adapter releases the inputs omitted by
    the handler's refusal mask. After a grant it returns the handler's
    owner and state on both ordinary edges. A fault adds no effects. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference
open PublicInvocation (publicStop published)
variable {k : Kind} {n : Nat} {w : Worker k n p q} {x : Input} {oracle : Provider.Oracle σ}

abbrev Invocation (p : Checked) (q : CheckedProc) (x : Input) (args : Slots) (oracle : Provider.Oracle σ) (host : σ) :=
  PublicInvocation.Runs p q x.policy args x.mem oracle host

inductive Granted (p : Checked) (q : CheckedProc) (x : Input) (k : Kind) (n : Nat)
    (oracle : Provider.Oracle σ) (host : σ) : Machine.Stop → Memory → σ → Prop where
  | returned (y : Answer) (ran : Invocation p q x (x.invoke k n) oracle host (.returned tag (y.reply x k n)) m h) :
      Granted p q x k n oracle host (.returned tag (y.out x k n)) m h
  | fault (ran : Invocation p q x (x.invoke k n) oracle host (.fault e) m h) :
      Granted p q x k n oracle host (.fault e) m h

theorem Refused.miss (t : Refused w x) :
    Invocation p q x (x.args k n) oracle host result m final ↔ Miss x k n (discarded w.handler n) host result m final := by
  have pub := (world n ⟨x,empty⟩).prefix t.same
  rw [Given.input] at pub
  have before (r) : Provider.Execution p x.policy oracle (Machine.frame q (x.args k n)) [] x.mem host r m final ↔
      Provider.Execution p x.policy oracle t.frame [] x.mem host r m final := (t.run empty).execution
  simp only [Invocation,PublicInvocation.Runs,before,Input.arity]
  exact refused t.done rfl (fun _ h => discarded_inside h) pub

private theorem sends (t : Grant w x) (y : Answer) :
    publicStop (x.args k n).size (.returned ok (t.output y)) = .returned ok (y.out x k n) := by
  have e : (x.args k n).size = (y.out x k n).size := by simp only [Input.args,Answer.out,size]
  rw [e]
  exact published (t.prefix_ y)

private theorem width (y : Answer) : (x.invoke k n).size = (y.reply x k n).size := by
  simp only [Input.invoke,Answer.reply,size]

private theorem pref_of_take (pub ret : Slots) (same : (ret.toList.take pub.size).toArray = pub) : Library.Prefix pub ret := by
  exact List.toArray_inj (same.trans Array.toArray_toList.symm)

theorem Grant.responds (t : Grant w x) (holds : w.preserves) :
    Invocation p q x (x.args k n) oracle host result m final ↔ Granted p w.handler x k n oracle host result m final := by
  constructor
  · rintro ⟨_,full,rfl⟩
    obtain ⟨r,after,obs,run,rest⟩ := t.invokes.mp full
    cases r with
    | fault e =>
      obtain ⟨rfl,mem,rfl⟩ := rest
      rw [t.fault] at mem
      subst m
      exact .fault ⟨_,run,rfl⟩
    | returned tag slots =>
      let answer := Answer.read slots (x.coordinates k).length
      have same : Library.Prefix (answer.reply x k n) slots := w.reply holds x run
      obtain ⟨rfl,rfl,rfl⟩ := (t.returns answer same).mp rest
      rw [sends]
      exact .returned answer ⟨_,run,by rw [width answer]; exact published same⟩
  · intro response
    cases response with
    | fault r =>
      obtain ⟨_,called,reply⟩ := r
      unfold publicStop at reply
      split at reply <;> try contradiction
      cases reply
      exact ⟨_,t.invokes.mpr ⟨_,_,_,called,rfl,(t.fault _).symm,rfl⟩,rfl⟩
    | returned y r =>
      obtain ⟨_,called,reply⟩ := r
      unfold publicStop at reply
      split at reply <;> try contradiction
      obtain ⟨rfl,same⟩ := Machine.Stop.returned.inj reply
      rw [width y] at same
      refine ⟨_,t.invokes.mpr ⟨_,_,_,called,?_⟩,sends t y⟩
      exact (t.returns y (pref_of_take _ _ same)).mpr ⟨rfl,rfl,rfl⟩

instance : Decidable (x.valid k) := by unfold Input.valid; infer_instance

def Behavior (p : Checked) (handler : CheckedProc) (x : Input) (k : Kind) (n : Nat) (oracle : Provider.Oracle σ) (host : σ) :=
  if x.valid k then Granted p handler x k n oracle host else Miss x k n (discarded handler n) host

theorem Worker.correct (w : Worker k n p q) (kept : w.preserves) :
    Invocation p q x (x.args k n) oracle host out m final ↔ Behavior p w.handler x k n oracle host out m final := by
  unfold Behavior
  split
  · rename_i yes
    obtain ⟨grant⟩ := w.grants x yes
    exact grant.responds kept
  · rename_i bad
    obtain ⟨refused⟩ := w.refuses x bad
    exact refused.miss

structure Selected (k : Kind) (n : Nat) (p : Checked) (q : CheckedProc) extends Worker k n p q where
  arity : handler.decl.args.length = 1+2*k.roles+n
  windows : handler.decl.childWindows.length = k.roles
  correct : ∀ {σ : Type} (oracle : Provider.Oracle σ) (x : Input) host out m final,
    Invocation p q x (x.args k n) oracle host out m final ↔ Behavior p handler x k n oracle host out m final

def selected? (p : Checked) (q : CheckedProc) (k : Kind) (n : Nat) : Option (Selected k n p q) := do
  let w ← worker? p q k n
  if h : w.handler.decl.args.length = 1+2*k.roles+n ∧ w.handler.decl.childWindows.length = k.roles ∧ w.preserves then
    return ⟨w,h.1,h.2.1,by intros; exact w.correct h.2.2⟩
  else none

end Vive.Compiler.Correspondence.SlicePair
