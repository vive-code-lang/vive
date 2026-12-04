-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Sites.Dispatch
import Vive.Compiler.Rendered.Releases.Methods
import ViveProofs.ABI.Resources.Threaded.Public
import ViveProofs.ABI.Resources.Aligned.Public
import ViveProofs.ABI.Resources.Runs.Public
import ViveProofs.ABI.Resources.Invocations

/-! An active drop receives the value in its declared slot. The
selected method determines the representation of that value,
the linked helpers, and any metadata read by the traversal. -/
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

inductive Input {r : Registry} {l : Native.Lowering} (text : String) : {ty : Ty} → Method r l ty → Mode → Payload → Payload → Value → Prop where
  | owner (rep : Represents .owner x v) :
      Input text (.owner alias) .ordinary x x v
  | plain (d : Destructor r l ty) (rep : Represents d.checked.shape x v) :
      Input text (.named h (.plain d)) .ordinary x x v
  | walker (d : Destructor r l ty Vive.Compiler.Rendered.Resources.recursive)
      (rep : RepresentsIn d.checked.image.family n d.checked.shape x v) :
      Input text (.named h (.walker d)) (.walk (Native.RecursiveDrop.walkName l.layout) frame n) x x v
  | object (d : Destructor r l ty (Vive.Compiler.Rendered.Resources.objects p))
      (rt : Vive.C.Resources.Aligned.Runtime hdr)
      (rep : Represents d.checked.plan.shape x v)
      (backed : Vive.C.Resources.Aligned.Backs p.container (layout p.element) m x.trace) :
      Input text (.named h (.object p d)) (.object hdr p layout m) x x v
  | mask (d : Destructor r l ty Vive.Compiler.Rendered.Resources.runs)
      (rt : Vive.C.Resources.Runs.checked text)
      (provided : Vive.C.Resources.Runs.Encoded r (l.layout.ctype ty) (l.layout.dropName ty) order backing raw x)
      (rep : Represents d.checked.shape x v) :
      Input text (.named h (.mask d)) (.runs order backing) raw x v

variable {method : Method r l ty}

theorem Input.paired (input : Input text method mode raw x v) (prior : Paired l₀ mem) :
    Paired (applied l₀ x.trace) (Reference.release v mem) := by
  cases input with
  | owner h | plain _ h | walker _ h | object _ _ h _ | mask _ _ _ h => exact Resources.paired h prior

def Calls (mode : Mode) (disposal : Disposal) : Prop :=
  match mode,disposal.receipts with
  | .object hdr cfg layout _,some entries =>
    entries.map Vive.C.Resources.Aligned.Step.item = disposal.trace ∧
      ∀ item ∈ entries, item.ok hdr cfg.container (layout cfg.element)
  | .object ..,none => False
  | _,none => True
  | _,some _ => False

inductive Observed (x : Payload) : Mode → Disposal → Prop where
  | regular (simple : Calls mode ⟨x.cleared,x.trace,none⟩) : Observed x mode ⟨x.cleared,x.trace,none⟩
  | allocated (read : Calls (.object h p abi m) ⟨x.cleared,x.trace,some entries⟩) :
      Observed x (.object h p abi m) ⟨x.cleared,x.trace,some entries⟩

theorem Observed.fields (ok : Observed x mode out) : out.payload = x.cleared ∧ out.trace = x.trace ∧ Calls mode out := by
  cases ok <;> exact ⟨rfl,rfl,by assumption⟩

end ViveProofs.ABI.Resources.Sites
