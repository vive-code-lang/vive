-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Requests.Backward
import ViveProofs.Expressions.Resources.Protocol
import Vive.Core.Reference.Provider.Log

/-! A finite prefix of the captured resource program can reach a
    particular native operation exactly when a prefix of the
    deployed worker can. The observation includes prepared argument
    slots, incoming memory and the complete host state. A provider
    can be partial or admit several responses at an earlier request. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Requests
open Reference Lexical.Owned.Exact
open Lexical.SmallStep (raisedAt)
open Lexical.SmallStep.Requested (Watcher native Pending)
open ViveProofs.Divergence (Configuration Continues Segment)

open FrameOccupancy.Composition (Inputs)
variable {o : Provider.Oracle σ} {w : Watcher σ}

def meaning (src : Meaning) (name : String) (policy : RunPolicy) (o : Provider.Oracle σ) (w : Watcher σ)
    (args : Slots) (m : Memory) (a : σ) :=
  Asking src.program src.suppliers policy o w (.start name args m a)

def Captured (src : Text) (name : String) (policy : RunPolicy) (o : Provider.Oracle σ) (w : Watcher σ)
    (args : Slots) (m : Memory) (a : σ) :=
  ∃ source, src.read name = .ok source ∧ meaning source name policy o w args m a

def Compiled (built : Result Checked) (target : String) (policy : RunPolicy) (o : Provider.Oracle σ) (w : Watcher σ)
    (args : Slots) (m : Memory) (a : σ) :=
  ∃ input g names q, built = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧
    g.findProc? target = some q ∧ Pending g policy o w q args m a

private theorem verified (c : Verified src g name target) (input : Inputs g.records c.worker.decl args)
    (valid : Provider.Supplies g o (Typed.Reply g.records)) :
    meaning src name policy o w args m a ↔ Pending g policy o w c.worker args m a := by
  let ctx := c.session policy input valid m a
  calc
    _ ↔ Asking src.program c.labels.workers policy o w (.start name args m a) := coupled c.coupled
    _ ↔ Pending c.labels.workers policy o w c.lexical args m a := family c.family ctx (src.program.value c.included)
    _ ↔ _ := linked c.link c.entry c.deployed

theorem compiled_iff (c : Resources.Certificate src built name target) (valid : c.accepts args o) :
    Captured src name policy o w args m a ↔ Compiled built target policy o w args m a := by
  simp [-Checked.findProc?_eq,Captured,c.read,Compiled,c.built,c.selected,c.verified.selected]
  exact verified c.verified valid.1 valid.2

theorem issued_iff {c : Resources.Certificate src built name target} (proof : Protocol c) (valid : src.accepts name args o) :
    Captured src name policy o w args m a ↔ Compiled built target policy o w args m a :=
  compiled_iff c ((c.accepts_iff proof.roles).mp valid)

theorem retained {src : Text} (ok : src.accepts name args o) (events : Provider.Observer σ δ) :
    src.accepts name args (Provider.recording o events) := by
  obtain ⟨m,parsed,q,found,input,valid⟩ := ok
  refine ⟨m,parsed,q,found,input,?_⟩
  intro n proc leaf hit declared xs mem h val next reply
  exact valid n proc leaf hit declared xs mem _ val _ reply.1

theorem history_iff {c : Resources.Certificate src built name target} (proof : Protocol c)
    (valid : src.accepts name args o) (events : Provider.Observer σ δ) (watch : Watcher (σ × List δ)) :
    Captured src name policy (Provider.recording o events) watch args m (a,[]) ↔
      Compiled built target policy (Provider.recording o events) watch args m (a,[]) :=
  issued_iff proof (retained valid events)

end Requests

end ViveProofs.Expressions.Resources
