-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.History.Physical
import ViveProofs.Expressions.Protocol
import Vive.Core.Reference.Provider.Log
import Vive.Core.Reference.Provider.Interruption

/-! A behavior records the completed native operations in order.
    A finite observation ends at a request, returned value, fault
    or blocked configuration, with its memory and host state.
    A divergent observation retains its entire receipt sequence. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

abbrev Log (σ : Type) := List (Receipt σ)

def contents : Provider.Observer σ (Receipt σ) :=
  fun leaf args m before answer after_ => [⟨⟨leaf,args,m,answer⟩,before,after_⟩]

def logging (o : Provider.Oracle σ) := Provider.recording o contents

def recorded (s : World σ) (log : Log σ) : World (σ × Log σ) := (s.1,s.2,log)

inductive End (α : Type) where
  | result (x : α)
  | request (leaf : NativeLeaf) (args : Slots)
  | fault (message : String)
  | blocked

inductive Observation (α σ : Type) where
  | at_ (log : Log σ) (out : End α) (world : World σ)
  | forever (events : Journal σ)

structure Interface (α : Type) where
  args : Slots
  publishes : α → Bool → Slots → Prop

def finite (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (q : CheckedProc) (ports : Interface α)
    (w : World σ) (e : End α) (z : World σ) :=
  match e with
  | .result r => ∃ ok out, ports.publishes r ok out ∧
    Provider.Execution g policy o (Machine.frame q ports.args) [] w.1 w.2 (.returned ok out) z.1 z.2
  | .request leaf args => Pending g policy o (Protocol.atRequest leaf args z) q ports.args w.1 w.2
  | .fault msg => Provider.Interrupted g policy o (Machine.frame q ports.args) [] w.1 w.2 (.fault msg) z.1 z.2
  | .blocked => Provider.Interrupted g policy o (Machine.frame q ports.args) [] w.1 w.2 .blocked z.1 z.2

def reference (g : Checked) (policy : RunPolicy) (o : Provider.Oracle σ) (q : CheckedProc) (ports : Interface α)
    (w : World σ) : Observation α σ → Prop
  | .at_ log out z => finite g policy (logging o) q ports (recorded w []) out (recorded z log)
  | .forever tape => History.Physical.history g policy o ⟨Machine.frame q ports.args,[],w.1,w.2⟩ tape

def compiled (build : Result Checked) (target : String) (ports : CheckedProc → Interface α)
    (policy : RunPolicy) (o : Provider.Oracle σ) (w : World σ) (report : Observation α σ) :=
  ∃ input g names q, build = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧
    g.findProc? target = some q ∧ reference g policy o q (ports q) w report

theorem selected {build : Result Checked} {input g : Checked} (built : build = .ok input) (chosen : input.prepareRoots target = .ok (g,names))
    (found : g.findProc? target = some q) : compiled build target ports policy o w obs ↔ reference g policy o q (ports q) w obs := by
  simp [-Checked.findProc?_eq,compiled,built,chosen,found]

end ViveProofs.Expressions.Behavior
