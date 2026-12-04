-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.Result

/-! A method is resolved in a portable closure of the selected program, with a checked source script and arity. Its actual scheduled call returns the physical provider result and contributes exactly one request and answer to the local journal. The physical pre-state can differ at every call, allowing arbitrary activity by sibling workers. -/
namespace Vive.C.Sync.Scheduled

open Core.Reference
open Library
open Interleaving.CallTree (Eval Selection select? port)
open Workers (Role)
open Runtime (driver Installed Profiles)
open Dialogue (Runs visible)
open TaskGroup.Scheduled (Publication)
variable {s : Installed text}

structure Method (p : Core.Checked) (r : Role) where
  name : String
  proc : Core.CheckedProc
  found : Machine.findProc p name = .ok proc
  plain : proc.decl.nativeLeaf = none
  check : Checked r p proc
  select : Selection p name
  width : proc.decl.args.length = (inputs r).size

def method? (p : Core.Checked) (r : Role) (name : String) : Option (Method p r) :=
  match loc : Machine.findProc p name with
  | .error _ => none
  | .ok q => do
    if ok : q.decl.nativeLeaf.isNone ∧ Checked r p q ∧ q.decl.args.length = (inputs r).size then
      return ⟨name,q,loc,Option.isNone_iff_eq_none.mp ok.1,ok.2.1,←select? p name,ok.2.2⟩
    else none

theorem publishes (profiles : Profiles p) : Publication p (driver s e) := by
  rintro name decl leaf found ext params m h out k ⟨d,eq,called⟩
  obtain ⟨sym,nat,run_⟩ := Runtime.actual called
  cases eq.symm.trans nat
  exact Runtime.publishes (profiles _ (List.mem_of_find?_eq_some (Provider.resolved found))) ext run_

def Initialized (r : Role) (v : Atomic.Reply) :=
  v.output.isSome = Atomic.Public.writes r.primitive v.ok ∧ v.ok = Atomic.Public.result r.primitive v.ok

def entry (r : Role) (x y z : UInt64) (v : Atomic.Reply) : Note := ⟨r.request x y z v.output,v⟩

private theorem allocation (r : Role) (alloc : (r.request x y z key).allocation val) :
    r.request x y z key = r.request x y z val := by
  cases r <;> rename_i op <;> cases op <;> try rfl
  all_goals cases alloc; rfl

private theorem actual {r : Role}
    (call : port (driver s e) observe (.external r.primitive.symbol) ((context x y z policy).slots (raw r)) {} [] resp log) :
    ∃ v, Initialized r v ∧ resp = (r.request x y z v.output).response v {} ∧ log = [entry r x y z v] := by
  obtain ⟨d,m,h,out,k,ext,ran,rfl,rfl⟩ := call
  simp only [driver,ext] at ran
  let key := (e r.primitive.symbol ((context x y z policy).slots (raw r)) h).key
  obtain ⟨q,t,valid,dec,_,exec,value_,_⟩ := Runtime.invoked ran
  have want := (r.request x y z key).operands (r.allocation (alloc := key))
  rw [r.operation,←send r (p := policy)] at want
  have same : r.request x y z key = q := Option.some.inj (want.symm.trans dec)
  subst q
  have words := Atomic.Public.initializes s.atom exec
  rw [r.operation] at words
  have alloc_ := allocated s.atom exec
  have issued := allocation r alloc_
  have got := heard (m := m) s.atom exec
  rw [r.operation,←send r (p := policy)] at got
  cases Option.some.inj value_
  refine ⟨t.reply,words,?_,?_⟩
  · rw [←issued]; rfl
  · simp [observe,ext,got,entry,←issued]

theorem Method.result {r : Role} (method : Method p r) (profile : Profiles p)
    (ran : Eval observe (driver s e) p policy (Machine.frame method.proc (args r x y z)) xs ok slots) :
    ∃ v, Initialized r v ∧ xs = [entry r x y z v] ∧ ok = Workers.choice r v ∧ Prefix (Scheduled.result r x y z v) slots := by
  let published := TaskGroup.Scheduled.publication (o := observe) (publishes (e := e) (s := s) profile)
  have source := method.select.replay method.found (by simp [method.plain]) quiet ran {}
  let ctx := context x y z policy
  have init : Dialogue.Returned p (port (driver s e) observe) method.proc (inputs r) ctx []
      (visible method.proc.decl.args.length (.returned ok slots)) {} xs := by
    refine ⟨.returned ok slots,?_,rfl⟩
    rw [start r]
    exact source
  have prog := method.check
  have trace := (prog.behavior (prog.2.supplied published)).mp init
  rw [layout] at trace
  obtain ⟨b,rawSlots,m,k,⟨resp,given,eq,rfl⟩,_,tail⟩ := Runs.call.mp trace
  obtain ⟨rfl,rfl⟩ := Machine.Stop.returned.inj eq
  obtain ⟨v,valid,rfl,rfl⟩ := actual given
  simp only [Atomic.Request.response,chosen] at tail
  obtain ⟨ret,rfl⟩ := finish valid.1 valid.2 tail
  rw [method.width,←size r (v := v) (x := x) (y := y) (z := z)] at ret
  exact ⟨v,valid,rfl,TaskGroup.Scheduled.visible_prefix ret⟩

end Vive.C.Sync.Scheduled
