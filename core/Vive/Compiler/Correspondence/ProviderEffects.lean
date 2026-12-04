-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Checkpoints
import Vive.Compiler.Correspondence.ProviderEvents
import Vive.Core.Reference.Provider.Prefix

/-! Obtain the paired instruction and effect histories from the
    actual provider machine, including suspended callers. -/
namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference
namespace Serial

structure Entry (σ : Type) where
  proc : CheckedProc
  args : Slots
  mem : Memory
  host : σ

structure Activation (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (entry : Entry σ)
    (pc : Nat) (slots : Slots) (events : List Event) (mem : Memory) (host : σ) : Prop where
  actual : Actual p entry.proc policy (entrySlots entry.proc entry.args) pc slots events
  effects : Effects p policy oracle events entry.mem entry.host mem host

inductive Stack (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (root : Entry σ) :
    Entry σ → List Machine.Continuation → Prop where
  | top : Stack p policy oracle root root []
  | suspend (outer : Stack p policy oracle root src ks) (caller : Activation p policy oracle src pc slots log m h)
      (site : src.proc.code[pc]? = some (.step (.call name types args ws) y n))
      (ready : prepareCall slots args ws = .ok (some (input,parents)))
      (found : Machine.findProc p name = .ok worker) (body : worker.decl.nativeLeaf = none) :
      Stack p policy oracle root ⟨worker,input,m,h⟩ (Provider.save ⟨src.proc,pc,slots⟩ args parents y n :: ks)

def Current (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (root : Entry σ)
    (frame : Machine.Frame) (ks : List Machine.Continuation) (m : Memory) (h : σ) :=
  ∃ args initial state events, Stack p policy oracle root ⟨frame.proc,args,initial,state⟩ ks ∧
    Activation p policy oracle ⟨frame.proc,args,initial,state⟩ frame.pc frame.slots events m h

def Containing (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (src : Entry σ) : Machine.Next → σ → Prop
  | .next f ks m,h => Current p policy oracle src f ks m h
  | .stop (.returned ok slots) m,h =>
    ∃ pc events, src.proc.code[pc]? = some (.ret ok) ∧ Activation p policy oracle src pc slots events m h
  | .stop (.fault _) _,_ => True

variable {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

private theorem begin_ (q : CheckedProc) : Current p policy oracle ⟨q,args,m,h⟩ (Machine.frame q args) [] m h :=
  ⟨_,_,_,[],.top,.start,.nil⟩

private theorem Activation.step
    (active : Activation p policy oracle src pc s log m h) (site : src.proc.code[pc]? = some (.step op y n))
    (act : Performs p src.proc.decl policy s op e ok slots) (effect : EffectOf p policy oracle e m h mem host) :
    Activation p policy oracle src (if ok then y else n) slots (log++[e]) mem host :=
  ⟨.act active.actual site act,active.effects.append (.cons effect .nil)⟩

private theorem Activation.called
    (active : Activation p policy oracle src pc s log m h)
    (site : src.proc.code[pc]? = some (.step (.call name ts args ws) y n))
    (prep : prepareCall s args ws = .ok (some (input,parents))) (found : Machine.findProc p name = .ok worker)
    (returned : Provider.Invocation p policy oracle worker input m h (.returned ok slots) mem host) :
    let value := restoreParents parents slots
    Activation p policy oracle src (if ok then y else n) (restoreArgs (moveArgs s args) args value)
      (log++[.returned (invocation s name ts args ws) ok value]) mem host :=
  active.step site (.returned (Reply.invoked prep found returned)) (.returned prep found returned)

private theorem Current.step (at_ : Current p policy oracle src f ks m state)
    (act : Provider.Step p policy oracle f ks m state next host) : Containing p policy oracle src next host := by
  obtain ⟨args,m₀,h₀,es,saved,live⟩ := at_
  cases act with
  | foreign call =>
    cases call with
    | dispatch site prep target_ native result =>
      have ran := live.called site prep target_ (by simp only [Provider.Invocation,native]; exact ⟨_,result,rfl,rfl⟩)
      exact ⟨_,_,_,_,saved,ran⟩
  | ordinary ran =>
    cases InstructionStep.observed ran with
    | fault _ => trivial
    | jump site => exact ⟨_,_,_,_,saved,.jump live.actual site,live.effects⟩
    | op site raw => exact ⟨_,_,_,_,saved,live.step site (.primitive raw) .primitive⟩
    | refused site decline => exact ⟨_,_,_,_,saved,live.step site (.declined decline) (.declined decline)⟩
    | call site prep found ordinary =>
      rename_i name types indices ws y n input parents callee
      have empty : callee.decl.nativeLeaf = none := by simpa using ordinary
      have chosen := saved.suspend live site prep (by simp [Machine.findProc,Checked.findProc?_eq,found]) empty
      exact ⟨_,_,_,[],chosen,.start,.nil⟩
    | ret site =>
      rcases f with ⟨q,pc,slots⟩
      cases saved with
      | top => exact ⟨_,_,site,live⟩
      | suspend suspended parent start ready selected native =>
        have exec := live.actual.result live.effects site
        have empty : q.decl.nativeLeaf = none := native
        have resumed := parent.called start ready selected (by simp only [Provider.Invocation,empty]; exact exec)
        exact ⟨_,_,_,_,suspended,resumed⟩

theorem current (path : Provider.Prefix p policy oracle q args m h f ks mem host) :
    Current p policy oracle ⟨q,args,m,h⟩ f ks mem host := by
  induction path with
  | begin => exact begin_ q
  | next _ one ih => exact ih.step one

theorem Stack.entered (saved : Stack p policy oracle root entry ks) :
    Provider.Prefix p policy oracle root.proc root.args root.mem root.host
      (Machine.frame entry.proc entry.args) ks entry.mem entry.host := by
  induction saved with
  | top => exact .begin
  | suspend _ prior site prep found local_ ih =>
    exact enter (prior.actual.extend prior.effects ih) site prep found local_

/-- The same characterization works for any frame of a serial
    prefix, including before a fault, blocked call or loop. -/
theorem current_iff :
    Provider.Prefix p policy oracle q args m h f ks mem host ↔ Current p policy oracle ⟨q,args,m,h⟩ f ks mem host := by
  refine ⟨current,?_⟩
  rintro ⟨_,_,_,_,saved,seen⟩
  exact seen.actual.extend seen.effects saved.entered

private theorem execution (run : Provider.Execution p policy oracle f ks m h out mem host)
    (prior : Current p policy oracle src f ks m h) : Containing p policy oracle src (.stop out mem) host := by
  induction run with
  | stop last => exact prior.step last
  | next edge _ ih => exact ih (prior.step edge)

end Serial

/-- A returning serial invocation is equivalent to an ordered
    physical instruction history whose effects run on the given
    initial memory and host and produce the stated final ones. -/
theorem execution_iff :
    Provider.Execution p policy oracle (Machine.frame q args) [] m h (.returned ok slots) mem host ↔
      ∃ pc events, q.code[pc]? = some (.ret ok) ∧ Actual p q policy (entrySlots q args) pc slots events ∧
        Effects p policy oracle events m h mem host := by
  constructor
  · intro run
    obtain ⟨pc,events,exit_,path,effects⟩ := Serial.execution run (Serial.begin_ q)
    exact ⟨pc,events,exit_,path,effects⟩
  · rintro ⟨_,_,exit_,path,effects⟩
    exact path.result effects exit_

/-- At an active instruction the lexical history has the entire
    series of effects since this worker entered, starting with
    the memory and host it received from its caller. -/
theorem Valid.effect_prefix {f : Machine.Frame} (valid : Valid s f.proc) (size : f.slots.size = f.proc.decl.slots.length)
    (run : Provider.Prefix s.graph policy oracle q args m h f ks mem host) :
    ∃ initial before entry events i,
      Serial.Stack s.graph policy oracle ⟨q,args,m,h⟩ ⟨f.proc,initial,before,entry⟩ ks ∧
      Serial.Activation s.graph policy oracle ⟨f.proc,initial,before,entry⟩ f.pc f.slots events mem host ∧
      Reached s f.proc i f.pc ∧ Projected s f.proc policy (entrySlots f.proc initial) i f.slots events := by
  obtain ⟨_,_,_,events,save,activation⟩ := Serial.current run
  have actual := activation.actual
  obtain ⟨i,here,seen⟩ := valid.project (actual.size.symm.trans size) actual
  exact ⟨_,_,_,events,i,save,activation,here,seen⟩

theorem Valid.effects (valid : Valid s q) (width : args.size = q.decl.args.length)
    (run : Provider.Execution s.graph policy oracle (Machine.frame q args) [] m h (.returned ok slots) mem host) :
    ∃ pc i events, q.code[pc]? = some (.ret ok) ∧ Reached s q i pc ∧ s.script.forms[i]? = some (.halt ok) ∧
      Projected s q policy (entrySlots q args) i slots events ∧ Effects s.graph policy oracle events m h mem host := by
  obtain ⟨pc,events,exit_,actual,chain⟩ := execution_iff.mp run
  obtain ⟨i,here,path⟩ := valid.project (by simp [entrySlots,Proc.slots,width]) actual
  exact ⟨pc,i,events,exit_,here,valid.exit here exit_,path,chain⟩

end Vive.Compiler.Correspondence.Frame.Order
