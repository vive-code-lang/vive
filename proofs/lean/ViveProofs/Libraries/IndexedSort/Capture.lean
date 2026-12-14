-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Specification.Executable
import Vive.Core.Reference.Library.Execution
import ViveProofs.Surface.Frontend
import ViveProofs.Libraries.IndexedSort.Sorter

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects (Window)

section

def ResultIs (ok : Bool) (out : Slots) (final : Memory) (host : σ) : Specification.Postcondition σ :=
  fun result m last => m = final ∧ last = host ∧ ∃ slots, result = some (ok,slots) ∧ Library.Prefix out slots

inductive Form where
  | borrowed
  | opened

def Form.call : Form → Nat
  | .borrowed => 0
  | .opened => 1

def Form.locals : Form → Nat
  | .borrowed => 0
  | .opened => 1

def Form.body (mode : Form) (shape : ObjectShape) (name : String) : List Instr :=
  match mode with
  | .borrowed => [.step (.call name [] [0] []) 1 2, .ret true, .ret false]
  | .opened =>
    [.step (.object (.view 3 0 (.lit 0) (.reg 1) ⟨shape.layout,.fromBytes⟩)) 1 4,
     .step (.call name [] [3] []) 2 5,
     .step (.len 2 3) 6 6,
     .ret true,
     .ret false,
     .step (.endLoans [3]) 4 4,
     .step (.endLoans [3]) 3 3]

/-- Captured snapshot, ordinary frontend selection, and the exact call
    and workers implementing the declared sort. -/
structure Caller (files : Vive.Source.Files) (root : String) where
  source : Surface.Translation files root
  proc : CheckedProc
  entry : source.selected.graph.findProc? root = some proc
  serial : source.selected.graph.procs.any Capabilities.usesSchedule = false
  callee : Target source.selected.graph
  name : callee.proc.decl.sourceName = "view_sort_unstable"

abbrev Caller.graph (s : Caller files root) := s.source.selected.graph

structure Capture (files : Vive.Source.Files) (root : String) (mode : Form) (shape : ObjectShape) (ord : Order Value)
    extends Caller files root where
  body : Body proc (mode.body shape callee.name) mode.locals
  sorter : Sorter source.selected.graph callee.proc shape ord

abbrev Capture.graph (c : Capture files root mode shape ord) := c.source.selected.graph

def caller (files : Vive.Source.Files) (root : String) (mode : Form) : Result (Caller files root) := do
  let source ← Surface.certify files root
  let graph := source.selected.graph
  match found : graph.findProc? root with
  | none => throw "sort: root procedure missing"
  | some proc =>
    let some sort := target graph proc mode.call | throw "sort: missing ordinary call at entry"
    if h : sort.proc.decl.sourceName = "view_sort_unstable" then
      if serial : graph.procs.any Capabilities.usesSchedule = false then
        return ⟨source,proc,found,serial,sort,h⟩
      else throw "sort: expected serial dispatch"
    else throw "sort: entry invokes a different procedure"

def Caller.body (s : Caller files root) (mode : Form) (shape : ObjectShape) :
    Result (PLift (Body s.proc (mode.body shape s.callee.name) mode.locals)) := do
  let some b := body? s.proc (mode.body shape s.callee.name) mode.locals | throw "sort: expected forwarding entry"
  return b

def capture (files : Vive.Source.Files) (root : String) (mode : Form)
    (reader : (p : Checked) → (q : CheckedProc) → Option (Sorter p q shape ord)) :
    Result (Capture files root mode shape ord) := do
  let s ← caller files root mode
  let body ← s.body mode shape
  let some sorter := reader s.graph s.callee.proc | throw "sort: unsupported worker graph or comparison"
  return ⟨s,body.down,sorter⟩

def certifyWords (files : Vive.Source.Files) (root : String) (mode : Form := .borrowed) :=
  capture files root mode word?

variable {w : Window}

theorem Capture.borrowed (c : Capture files root .borrowed w.shape ord) (backing : w.storable m)
    (size : w.n < UInt64.size) : Produces c.graph pol (Machine.frame c.proc (input w)) m
      (fun ok out t => out = input w ∧ Outcome w ord m ok t) := by
  obtain ⟨fuel,ok,_,t,ran,rfl,post⟩ := c.sorter.run (pol := pol) backing size
  refine Produces.start c.body (n := 1) (s := Bank.empty.set 0 (some (.byteView w.view))) ?_ rfl
  refine At.call c.callee (c.body.site 0) id ran rfl (restore_keep rfl) ?_
  cases ok with
  | true => exact At.finish (c.body.site 1) (input w) rfl ⟨rfl,post⟩
  | false => exact At.finish (c.body.site 2) (input w) rfl ⟨rfl,post⟩

theorem Capture.words (c : Capture files root .borrowed (.scalar .word) Words.order)
    (backing : (Words.window v).storable m) (size : v.length < UInt64.size) :
    ∃ fuel t, Returns c.graph pol fuel (Machine.frame c.proc #[some (.byteView v)]) m true #[some (.byteView v)] t ∧
      Words.Correct v m t := by
  obtain ⟨fuel,ok,_,t,ran,rfl,h⟩ := c.borrowed (pol := pol) backing size
  obtain ⟨rfl,done⟩ := Words.outcome h
  exact ⟨fuel,t,ran,done⟩

/-- The expanded source has the same total postcondition under every
    provider. The public dispatcher reaches the same observation for
    every sufficient instruction budget. -/
def Capture.Readback (c : Capture files root form sh o) (policy : RunPolicy) (args : Slots) (m : Memory)
    (ok : Bool) (out : Slots) (final : Memory) :=
  (∀ (σ : Type) (oracle : Provider.Oracle σ) (host : σ),
    Specification.Correct c.source.selected.whole.meaning root policy oracle args m host (ResultIs ok out final host)) ∧
  ∃ cost slots, Prefix out slots ∧ ∀ fuel, cost ≤ fuel →
    Scheduler.callable c.graph c.proc args policy fuel m = .ok (.returned ok slots,final)

theorem Capture.readback (c : Capture files root form sh o)
    (ran : Returns c.graph pol fuel (Machine.frame c.proc args) m ok out t) :
    c.Readback pol args m ok out t := by
  obtain ⟨slots,exec,pref⟩ := ran
  constructor
  · intro σ oracle host
    exact Specification.correct_of_exec c.source.selected.whole c.entry exec ⟨rfl,rfl,slots,rfl,pref⟩
  · refine ⟨fuel,slots,pref,fun count bound => ?_⟩
    simp [Scheduler.callable,show c.graph.procs.any Capabilities.usesSchedule = false from c.serial,Library.more exec bound]

theorem Capture.orderedWords (c : Capture files root .borrowed (.scalar .word) Words.order)
    (backing : (Words.window v).storable m) (size : v.length < UInt64.size) :
    ∃ t, c.Readback policy #[some (.byteView v)] m true #[some (.byteView v)] t ∧ Words.Correct v m t := by
  obtain ⟨_,t,ran,sorted⟩ := c.words backing size
  exact ⟨t,c.readback ran,sorted⟩

end

namespace Opened

def permits (sh : ObjectShape) (data : ByteView) (n : Nat) :=
  n*sh.layout.size ≤ data.length ∧ (n = 0 ∨ data.start % sh.layout.alignment = 0)

instance (sh data n) : Decidable (permits sh data n) := by unfold permits; infer_instance

def view (data : ByteView) (n : Nat) := {data with length := n}

def args (data : ByteView) (n : Nat) (ok : Bool) : Slots :=
  #[some (.byteView data),reg n,if ok then reg n else none]

def result (sh : ObjectShape) (ord : Order Value) (data : ByteView) (n : Nat) (m : Memory) : Post :=
  fun ok out t => out = args data n ok ∧
    if permits sh data n then Outcome ⟨sh,view data n⟩ ord m ok t else ok = false ∧ t = m

theorem backed (safe : Interleaving.valid m data) (allowed : permits sh data n) : (Window.mk sh (view data n)).backed m := by
  refine ⟨safe.1,?_,safe.2.2⟩
  rw [Window.bytes,ByteView.extent_eq]
  exact Nat.le_trans (Nat.add_le_add_left allowed.1 data.start) safe.2.1

private def bank (data : ByteView) (n : Nat) := (Bank.empty.set 0 (some (.byteView data))).set 1 (reg n)
private def opened (data : ByteView) (n : Nat) := (bank data n).set 3 (some (.byteView (view data n)))

private theorem enter (size : n < UInt64.size) :
    runOp pol (packed 4 (bank data n)) m (.object (.view 3 0 (.lit 0) (.reg 1) ⟨sh.layout,.fromBytes⟩)) =
      if permits sh data n then .ok ⟨true,packed 4 (opened data n),m⟩ else .ok ⟨false,packed 4 (bank data n),m⟩ := by
  simp only [runOp,objectOp,show (ObjectShape.Opening.mk sh.layout .fromBytes).byElement = false from rfl,
    show readByteView (packed 4 (bank data n)) 0 = .ok data from rfl,
    show readArg (packed 4 (bank data n)) (.lit 0) = .ok 0 from rfl,
    show readArg (packed 4 (bank data n)) (.reg 1) = .ok n.toUInt64 from rfl,
    bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' size,UInt64.toNat_zero]
  by_cases enough : n*sh.layout.size ≤ data.length
  · have h := Nat.not_lt.mpr enough
    by_cases empty : n = 0 <;> by_cases aligned : data.start % sh.layout.alignment = 0 <;>
      simp [permits,ByteView.window,h,enough,empty,aligned] <;> rfl
  · simp [permits,ByteView.window,enough,Nat.lt_of_not_ge enough]

theorem run (c : Capture files root .opened sh ord) (safe : Interleaving.valid m data) (external : data.external) (size : n < UInt64.size) :
    Produces c.graph pol (Machine.frame c.proc (args data n false)) m (result sh ord data n m) := by
  refine Produces.start c.body (n := 4) (s := bank data n) ?_ rfl
  have step_ := enter (pol := pol) (m := m) (sh := sh) (data := data) size
  by_cases want : permits sh data n
  · rw [if_pos want] at step_
    refine At.advance (c.body.site 0) step_ ?_
    obtain ⟨fuel,ok,_,t,ran,rfl,post⟩ := c.sorter.run (pol := pol) (w:=⟨sh,view data n⟩) ⟨backed safe want,external⟩ size
    refine At.call c.callee (c.body.site 1) id ran rfl (restore_keep rfl) ?_
    have done : result sh ord data n m ok (args data n ok) t := ⟨rfl,by rwa [if_pos want]⟩
    cases ok with
    | true =>
      refine At.write (c.body.site 2) 2 n.toUInt64 rfl ?_
      refine At.clear (c.body.site 6) 3 rfl ?_
      exact At.finish (c.body.site 3) (args data n true) rfl done
    | false =>
      refine At.clear (c.body.site 5) 3 rfl ?_
      exact At.finish (c.body.site 4) (args data n false) rfl done
  · rw [if_neg want] at step_
    refine At.advance (c.body.site 0) step_ ?_
    exact At.finish (c.body.site 4) (args data n false) rfl ⟨rfl,by simp [want]⟩

end Opened

theorem Capture.opened (c : Capture files root .opened sh ord) (safe : Interleaving.valid m data) (external : data.external) (size : n < UInt64.size) :
    ∃ ok t, c.Readback pol (Opened.args data n false) m ok (Opened.args data n ok) t ∧
      if Opened.permits sh data n then Outcome ⟨sh,Opened.view data n⟩ ord m ok t else ok = false ∧ t = m := by
  obtain ⟨_,ok,_,t,ran,rfl,post⟩ := Opened.run c safe external size
  exact ⟨ok,t,c.readback ran,post⟩

end ViveProofs.Libraries.IndexedSort
