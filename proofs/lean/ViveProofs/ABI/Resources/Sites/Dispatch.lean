-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Sites.Inputs

/-! Invoke the checked family on the original unit and runtime
header. The resulting trace consists of the releases of the
represented payload in their exact disposal order. -/
namespace ViveProofs.ABI.Resources.Sites

open Vive.Core
open Vive.Compiler.Rendered.Releases (Method Body)
open Vive.Compiler.Rendered.Resources (Destructor)
open Native.Resources.Sites (expected)
open Vive.C.Resources (Shape Payload Registry)
open Vive.C.Resources.Sites (Mode Disposal interpret basic adjusted)
open Vive.C.Mapped.Owners (Ledger)
open ViveProofs.ABI.Mapped.Owners (Paired)
open Reference (Value Memory)

variable {defs : List String} {r : Registry} {l : Native.Lowering} {ty : Ty}
variable {text : String} {mode : Mode} {raw x : Payload} {v : Value}
variable {mem : Memory} {l₀ : Ledger}

open Vive.Compiler.Rendered.Releases (target)
open Vive.C.Resources (read)

private theorem ordinary (rt : Vive.C.Resources.Header.Checked text) (rep : Represents s x v)
    (found : (read defs).plan alias name = some s.plan) :
    interpret .ordinary text alias name defs x = some ⟨x.cleared,x.trace,none⟩ := by
  have ran := rep.performs
  change s.plan.runBy Vive.C.Resources.retire x = some (x.cleared,x.trace) at ran
  simp [interpret,rt.parsed,found,Vive.C.Resources.Header.links,ran,basic]

variable {method : Method (read defs) l ty}

theorem Input.responds (input : Input text method mode raw x v) (rt : Vive.C.Resources.Header.Checked text) :
    ∃ out, interpret mode text (l.layout.ctype ty) (expected l.layout ty) defs raw = some out ∧ Observed x mode out := by
  cases input with
  | @owner _ _ alias rep =>
    rw [alias]
    exact ⟨_,ordinary rt rep (Invocations.direct_owner _),.regular trivial⟩
  | @plain ty x v h d rep =>
    rw [target h]
    exact ⟨_,ordinary rt rep d.checked.destructor,.regular trivial⟩
  | @walker ty n x v h frame d rep =>
    rw [target h]
    have used := Threaded.step d.checked frame rep
    unfold Threaded.symbols at used
    refine ⟨_,?_,.regular trivial⟩
    simp [interpret,Vive.C.Resources.Threaded.run,rt.parsed,Vive.C.Resources.Header.links,used,basic]
  | @object ty p hdr x v layout m h d head rep backed =>
    rw [target h]
    obtain ⟨entries,actual,original,valid⟩ := Vive.C.Resources.Aligned.collected head backed
    have ran := rep.performs
    change d.checked.plan.shape.plan.runBy Vive.C.Resources.retire _ = _ at ran
    refine ⟨_,?_,.allocated (entries := entries) ⟨original,valid⟩⟩
    simp [interpret,Vive.C.Resources.Aligned.steps,head.clears,d.checked.plan.destructor,ran,actual,adjusted,original]
  | @mask ty order backing raw x v h d head provided rep =>
    rw [target h]
    have ran := rep.performs
    change d.checked.shape.plan.runBy Vive.C.Resources.retire x = some (x.cleared,x.trace) at ran
    have init := Vive.C.Resources.Runs.prepared head provided
    refine ⟨_,?_,.regular trivial⟩
    simp [interpret,Vive.C.Resources.Runs.steps,rt.parsed,Vive.C.Resources.Header.links,d.checked.destructor,init,ran,basic]

def ledger (book : Ledger) (out : Disposal) :=
  let after_ := applied book out.trace
  match out.receipts with
  | none => after_
  | some entries => Vive.C.Resources.Aligned.recorded book after_ entries

theorem Observed.recorded (ok : Observed x mode out) : out.ledger .specified l₀ = some (ledger l₀ out) := by
  cases ok with
  | regular => exact replay _ _
  | allocated h => simp [Disposal.ledger,ledger,Vive.C.Resources.Aligned.enact,h.1,replay]

theorem Observed.paired (ok : Observed x mode out) (pair_ : Paired (applied l₀ x.trace) mem) :
    Paired (ledger l₀ out) mem := by
  cases ok with
  | regular => exact pair_
  | allocated _ => exact ⟨pair_.attempts,pair_.owners,pair_.released,pair_.held⟩

end ViveProofs.ABI.Resources.Sites
