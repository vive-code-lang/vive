-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Reports

/-! At a blocked call the lexical state already contains the final memory.
    At a supplied fault the caller may still need to discharge resources.
    The issuing supplier contributes the diagnostic, its own final memory
    and the host state in the source derivation. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

open Reference Lexical.Owned.Exact
open Interruption
open FrameOccupancy.Composition (Inputs)
variable {oracle : Provider.Oracle σ}

def Meaning.failure (src : Meaning) (policy : RunPolicy) (oracle : Provider.Oracle σ) :=
  SupplyFailure src.suppliers policy oracle

def Meaning.cut (src : Meaning) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (name : String) (args : Slots) (m : Memory) (h : σ) :=
  Reaches src.program (src.supply policy oracle) (src.failure policy oracle) (.start name args m h)

def Meaning.issue (src : Meaning) (policy : RunPolicy) (oracle : Provider.Oracle σ) (name : String)
    (args : Slots) (m : Memory) (h : σ) (cause : Provider.Incident) (at_ : Memory) (k : σ) :=
  ∃ events origin, src.cut policy oracle name args m h events origin ∧ origin.cause = cause ∧ origin.mem = at_ ∧ origin.host = k

def Text.issue (t : Text) (policy : RunPolicy) (oracle : Provider.Oracle σ) (name : String)
    (args : Slots) (m : Memory) (h : σ) (cause : Provider.Incident) (at_ : Memory) (k : σ) :=
  ∃ src, t.read name = .ok src ∧ src.issue policy oracle name args m h cause at_ k

def CompiledIncident (compiled : Result Checked) (target : String) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (m : Memory) (h : σ) (cause : Provider.Incident) (out : Memory) (k : σ) :=
  ∃ input g names q, compiled = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧ g.findProc? target = some q ∧
    Provider.Interrupted g policy oracle (Machine.frame q args) [] m h cause out k

namespace Reports
variable {c : Verified src g name target} (r : Reports c)
    (inputs : Inputs g.records c.worker.decl args) (supplied : Provider.Supplies g oracle (Typed.Reply g.records))
include r

theorem cut :
    src.cut policy oracle name args m h = Observed src.program (c.session policy inputs supplied m h) (.start name args m h) := by
  unfold Meaning.cut Meaning.supply Meaning.failure
  rw [c.providers _ policy oracle,r.supplier policy oracle]
  rfl

include inputs supplied in
theorem blocks :
    src.issue policy oracle name args m h .blocked n k ↔ Provider.Interrupted g policy oracle (Machine.frame c.worker args) [] m h .blocked n k := by
  let ctx := c.session policy inputs supplied m h
  rw [Meaning.issue,r.cut inputs supplied]
  exact ((c.family.interruptions ctx (src.program.value c.included)).blocked_iff.trans Provider.Interrupted.blocked_iff.symm).trans r.outer

include inputs supplied in
theorem faults :
    (∃ n, src.issue policy oracle name args m h (.fault why) n k) ↔
      ∃ n, Provider.Interrupted g policy oracle (Machine.frame c.worker args) [] m h (.fault why) n k := by
  let ctx := c.session policy inputs supplied m h
  calc
    _ ↔ Interruption.Failed src.program ctx why k := by
      simp only [Meaning.issue,r.cut inputs supplied]
      constructor
      · rintro ⟨_,events,origin,path,cause,_,host⟩; exact ⟨events,origin,path,cause,host⟩
      · rintro ⟨events,origin,path,cause,host⟩; exact ⟨_,events,origin,path,cause,rfl,host⟩
    _ ↔ ∃ n, Interruption.Fault ctx why n k := (c.family.interruptions ctx (src.program.value c.included)).fault_iff
    _ ↔ _ := exists_congr (fun _ => Provider.Interrupted.fault_iff.symm.trans r.outer)

include inputs supplied in
theorem incident (inert : InertContexts src.program c.labels.workers c.notes) :
    src.issue policy oracle name args m h cause n k ↔ Provider.Interrupted g policy oracle (Machine.frame c.worker args) [] m h cause n k := by
  cases cause with
  | blocked => exact r.blocks inputs supplied
  | fault msg =>
    let ctx := c.session policy inputs supplied m h
    rw [Meaning.issue,r.cut inputs supplied]
    have exact_ := c.family.fault_contexts (msg := msg) (final := n) (k := k) ctx (src.program.value c.included) inert
    rw [faulted_iff] at exact_
    exact (exact_.trans Provider.Interrupted.fault_iff.symm).trans r.outer

end Reports

namespace Certificate
variable (c : Resources.Certificate t compiled name target) (r : Reports c.verified) (valid : c.accepts args oracle)

include c in
theorem compiled_incident :
    CompiledIncident compiled target policy oracle args m h cause n k ↔
      Provider.Interrupted c.graph policy oracle (Machine.frame c.verified.worker args) [] m h cause n k := by
  simp [-Checked.findProc?_eq,CompiledIncident,c.built,c.selected,c.verified.selected]

include r valid in
theorem blocks_iff :
    t.issue policy oracle name args m h .blocked n k ↔ CompiledIncident compiled target policy oracle args m h .blocked n k := by
  rw [c.compiled_incident]
  simpa [Text.issue,c.read] using r.blocks valid.1 valid.2

include r valid in
theorem faults_iff :
    (∃ n, t.issue policy oracle name args m h (.fault why) n k) ↔
      ∃ n, CompiledIncident compiled target policy oracle args m h (.fault why) n k := by
  simpa [Text.issue,c.read,c.compiled_incident] using r.faults valid.1 valid.2

include r valid in
theorem incident_iff (inert : InertContexts c.meaning.program c.verified.labels.workers c.verified.notes) :
    t.issue policy oracle name args m h cause n k ↔ CompiledIncident compiled target policy oracle args m h cause n k := by
  rw [c.compiled_incident]
  simpa [Text.issue,c.read] using r.incident valid.1 valid.2 inert

end Certificate

end ViveProofs.Expressions.Resources
