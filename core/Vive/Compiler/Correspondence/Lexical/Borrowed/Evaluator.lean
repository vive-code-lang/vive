-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Driving
import Vive.Compiler.Correspondence.Lexical.Hosted.Executable

/-! Evaluate the independent program with mixed arguments and a
    caller-supplied memory. Execution recovers every finite source trace
    and final memory at all sufficiently large evaluation budgets. -/
namespace Vive.Compiler.Correspondence.Lexical.Borrowed
open Core.Reference
namespace Program

abbrev Driver (ω := Memory) := String → Actuals → ω → Option (Observation ω)
variable {channel : Channel} [Executable channel]
private def observed (f : Driver ω) : Behavior ω := fun n xs m v s => ∃ log, f n xs m = some (log,v,s)

def responder (p : Program channel) (next : Driver channel.carrier) (d : Definition) (env : Roots) : Handler channel.carrier :=
  fun req args mem => do
    match req with
    | .foreign f => Executable.send (ch := channel) f args mem
    | .launch g n => Executable.propose (ch := channel) (p.grant g n) mem
    | .access name kind =>
      if !d.decl.params.access name kind then none else return channel.perform kind (← env name) mem args
    | .procedure n ls =>
      let k ← d.resolve n
      let fn ← p k
      unless d.decl.params.lends fn.decl.params ls do none
      let xs ← fn.decl.params.supply env ls args
      return (← next k xs mem).2

private theorem responds {p : Program channel} : answers (p.responder next d env) e a b ↔ p.reply (observed next) d env e a b := by
  rcases e with ⟨req,args,val⟩
  cases req with
  | foreign f => exact Executable.received (ch := channel) _ _ _ _ _
  | launch g n => exact Executable.admitted (ch := channel) _ _ _ _
  | access name kind =>
    cases ok : d.decl.params.access name kind <;> cases h : env name <;> simp [answers,responder,reply,ok,h]
  | procedure name ls =>
    cases h : d.resolve name <;> simp [answers,responder,reply,h]
    rename_i key
    cases g : p key <;> simp [g]
    rename_i fn
    cases h : d.decl.params.lends fn.decl.params ls <;> simp [h]
    cases t : fn.decl.params.supply env ls args <;> simp [t]
    rename_i xs
    cases k : next key xs a <;> simp [observed,k]
    rename_i result
    rcases result with ⟨tr,val,final⟩
    simp

def evaluate (p : Program channel) : Nat → Driver channel.carrier
  | 0,_,_,_ => none
  | n+1,name,xs,mem => do
    let f ← p name
    let (args,env) ← f.decl.params.read xs
    runBody f.decl.body n (p.responder (evaluate p n) f env) args mem

private theorem evaluated {p : Program channel} : p.evaluate (n+1) name xs mem = some out ↔
    ∃ f args env, p name = some f ∧ f.decl.params.read xs = some (args,env) ∧
      runBody f.decl.body n (p.responder (evaluate p n) f env) args mem = some out := by
  cases h : p name <;> simp [evaluate,h]
  rename_i f
  cases r : f.decl.params.read xs <;> simp [r]
  rename_i pair
  cases pair; simp [and_assoc]

def Run (p : Program channel) (name : String) (xs : Actuals) (mem : channel.carrier) (log : List Event) (v : Option Packet) (final : channel.carrier) :=
  ∃ fn words roots, p name = some fn ∧ fn.decl.params.read xs = some (words,roots) ∧
    fn.decl.body.yields words log v ∧ Region.Trace (p.reply p.produces fn roots) mem log final

omit [Executable channel] in
theorem Run.produces {p : Program channel} (h : p.Run name xs mem log value s) : p.produces name xs mem value s := by
  obtain ⟨_,_,_,found,args,body,trace⟩ := h
  exact produces_iff.mpr ⟨_,_,_,_,found,args,body,trace⟩

theorem sound {p : Program channel} (h : p.evaluate n name xs mem = some (log,v,s)) : p.Run name xs mem log v s := by
  induction n generalizing name xs mem log v s with
  | zero => cases h
  | succ n ih =>
    obtain ⟨_,_,_,fn,args,run⟩ := evaluated.mp h
    obtain ⟨body,results⟩ := body_sound run
    have sub : includes (observed (p.evaluate n)) p.produces := fun ⟨_,ok⟩ => (ih ok).produces
    exact ⟨_,_,_,fn,args,body,results.refine (fun r => forward sub (responds.mp r))⟩

private def stable (f : Nat → Prop) := ∃ n, ∀ k, n ≤ k → f k

private def eventually (p : Program channel) : Behavior channel.carrier :=
  fun name xs mem v s => ∃ log, stable (fun k => p.evaluate k name xs mem = some (log,v,s))

private theorem answer {p : Program channel} (src : p.reply p.eventually d env e a b) :
    stable (fun k => answers (p.responder (p.evaluate k) d env) e a b) := by
  rcases e with ⟨req,args,out⟩
  cases req with
  | foreign _ | launch _ _ | access _ _ => exact ⟨0,fun _ _ => responds.mpr src⟩
  | procedure n ls =>
    obtain ⟨_,_,_,s,f,permit,g,log,k,run⟩ := src
    exact ⟨k,fun _ big => responds.mpr ⟨_,_,_,s,f,permit,g,log,run _ big⟩⟩

private theorem trace {p : Program channel} (tr : Region.Trace (p.reply p.eventually d env) mem log final) :
    stable (fun k => Region.Trace (answers (p.responder (p.evaluate k) d env)) mem log final) := by
  induction tr with
  | nil => exact ⟨0,fun _ _ => .nil⟩
  | cons first _ ih =>
    obtain ⟨a,u⟩ := answer first
    obtain ⟨b,v⟩ := ih
    exact ⟨max a b,fun k large => .cons (u k (by omega)) (v k (by omega))⟩

private theorem responds_enough {p : Program channel} (found : p name = some d) (input : d.decl.params.read xs = some (ws,env))
    (src : d.decl.body.yields ws log v) (tr : Region.Trace (p.reply p.eventually d env) mem log s) :
    stable (fun k => p.evaluate k name xs mem = some (log,v,s)) := by
  obtain ⟨a,h⟩ := body_enough src
  obtain ⟨b,j⟩ := trace tr
  refine ⟨max a b+1,?_⟩
  rintro (_|k) large
  · omega
  · exact evaluated.mpr ⟨_,_,_,found,input,h (by omega) (j k (by omega))⟩

private theorem enough_tree (n : Nat) (p : Program channel) : includes (p.tree n) p.eventually := by
  induction n with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih =>
    rintro _ _ _ _ _ ⟨_,_,_,log,d,r,src,tr⟩
    exact ⟨log,responds_enough d r src (tr.refine (forward ih))⟩

theorem Run.enough {p : Program channel} (src : p.Run name xs mem log value final) :
    ∃ n, ∀ k, n ≤ k → p.evaluate k name xs mem = some (log,value,final) := by
  obtain ⟨_,_,_,fn,input,body,answers⟩ := src
  have events : includes p.produces p.eventually := fun ⟨n,r⟩ => enough_tree n p r
  exact responds_enough fn input body (answers.refine (forward events))

theorem evaluate_iff {p : Program channel} :
    p.produces name xs m v state ↔ ∃ fuel log, p.evaluate fuel name xs m = some (log,v,state) := by
  constructor
  · rintro ⟨k,r⟩
    obtain ⟨tr,n,run⟩ := enough_tree k p r
    exact ⟨n,tr,run n (by omega)⟩
  · rintro ⟨_,_,run⟩; exact (sound run).produces

theorem Run.unique {p : Program channel} (l : p.Run name xs mem tr value final) (r : p.Run name xs mem tr' value' final') :
    (tr,value,final) = (tr',value',final') := by
  obtain ⟨i,a⟩ := l.enough
  obtain ⟨j,b⟩ := r.enough
  exact Option.some.inj ((a (max i j) (by omega)).symm.trans (b (max i j) (by omega)))

end Program

end Vive.Compiler.Correspondence.Lexical.Borrowed
