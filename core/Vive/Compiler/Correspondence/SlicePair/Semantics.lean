-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Call

/-! A pair adapter preserves all its public slots if preflight
    refuses. After a grant it returns the handler's owner and state
    on both ordinary edges. Its fault adds no resource effects. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference
open PublicInvocation (publicStop published)
variable {k : Kind} {n : Nat} {w : Worker k n p q} {x : Input} {oracle : Provider.Oracle σ}

abbrev Invocation (p : Checked) (q : CheckedProc) (x : Input) (args : Slots) (oracle : Provider.Oracle σ) (host : σ) :=
  PublicInvocation.Runs p q x.policy args x.mem oracle host

def Miss (x : Input) (k : Kind) (n : Nat) (host : σ) (out : Machine.Stop) (m : Memory) (final : σ) :=
  out = .returned false (x.args k n) ∧ m = x.mem ∧ final = host

inductive GrantResult (body : Machine.Stop → Memory → σ → Prop) (input output : Answer → Slots) :
    Machine.Stop → Memory → σ → Prop where
  | returned (y : Answer) (effect : body (.returned tag (input y)) m h) : GrantResult body input output (.returned tag (output y)) m h
  | fault (effect : body (.fault e) m h) : GrantResult body input output (.fault e) m h

abbrev Wrapped (p : Checked) (q : CheckedProc) (x : Input) (k : Kind) (n : Nat) (oracle : Provider.Oracle σ) (host : σ) :=
  GrantResult (Invocation p q x (x.dispatch k n) oracle host) (fun y => y.reply x k n) (fun y => y.out x k n)

theorem Refused.miss (t : Refused w x) :
    Invocation p q x (x.args k n) oracle host result m final ↔ Miss x k n host result m final := by
  have pub := (world n ⟨x,empty⟩).prefix t.same
  rw [Given.input] at pub
  have same (r) : Provider.Execution p x.policy oracle (Machine.frame q (x.args k n)) [] x.mem host r m final ↔
      r = .returned false t.frame.slots ∧ m = x.mem ∧ final = host :=
    (t.run empty).execution.trans (Provider.Execution.ordinary_iff (Library.ret (n:=0) t.done))
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨rfl,mem,host_⟩ := (same _).mp h
    exact ⟨published pub,mem,host_⟩
  · rintro ⟨rfl,mem,host_⟩
    exact ⟨_,(same _).mpr ⟨rfl,mem,host_⟩,published pub⟩

private theorem sends (t : Grant w x) (y : Answer) :
    publicStop (x.args k n).size (.returned ok (t.output y)) = .returned ok (y.out x k n) := by
  have e : (x.args k n).size = (y.out x k n).size := by simp only [Input.args,Answer.out,size]
  rw [e]
  exact published (t.prefix_ y)

private theorem width (y : Answer) : (x.dispatch k n).size = (y.reply x k n).size := by
  simp only [Input.dispatch,Answer.reply,size]

private theorem pref_of_take (pub ret : Slots) (same : (ret.toList.take pub.size).toArray = pub) : Library.Prefix pub ret := by
  exact List.toArray_inj (same.trans Array.toArray_toList.symm)

theorem Grant.responds (t : Grant w x) (holds : w.preserves) :
    Invocation p q x (x.args k n) oracle host result m final ↔ Wrapped p w.handler x k n oracle host result m final := by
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
      let answer := Answer.read slots (x.send k).length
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

def Answer.handler (y : Answer) (x : Input) (k : Kind) := frame y.owner (x.windows k).args y.state

abbrev Granted (p : Checked) (handler : CheckedProc) (x : Input) (k : Kind) (n : Nat) (oracle : Provider.Oracle σ) (host : σ) :=
  GrantResult (Invocation p handler x (x.invoke k n) oracle host) (fun y => y.handler x k n) (fun y => y.out x k n)

instance : Decidable (x.valid k) := by unfold Input.valid; infer_instance

def Behavior (p : Checked) (handler : CheckedProc) (x : Input) (k : Kind) (n : Nat) (oracle : Provider.Oracle σ) (host : σ) :=
  if x.valid k then Granted p handler x k n oracle host else Miss x k n host

theorem Worker.local_ (w : Worker k n p q) (kept : w.preserves) (no : k ≠ .ranges) :
    Invocation p q x (x.args k n) oracle host out m final ↔ Behavior p w.handler x k n oracle host out m final := by
  unfold Behavior
  split
  · rename_i yes
    obtain ⟨grant⟩ := w.grants x (.inr yes)
    simpa only [Wrapped,Granted,Input.dispatch_invoke x k no,Answer.reply,Input.send,if_neg no,Answer.handler] using grant.responds kept
  · rename_i bad
    obtain ⟨refused⟩ := w.refuses x no bad
    exact refused.miss

end Vive.Compiler.Correspondence.SlicePair
