-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Worker
import Vive.C.Scalar.Definitions
import Vive.C.Scalar.Worker.LabelIndex
import Vive.C.TranslationUnit
import Vive.Core.Native.FloatingC.Block
import Vive.Core.Reference.FloatingSequence

/-!
# Validating the labeled C body of a floating worker

The signature check aligns physical parameters and local declarations
by position and unsigned carrier. `Chain` validates the actual
expressions and conditional branches along the success path from
the entry jump to its return. Any possible refusal leads to a
failure return. Labels may differ from the Core program counters.

`locate?` reads the complete definition of the intended worker
from a translation unit and retains the source text and its parse.
-/

namespace Vive.Core.Native.FloatingC

open C.Floating (Worker Fragment carrier)
open C.Scalar (Variable CType)
namespace Workers

abbrev Action := Reference.FloatingSequence.Action

private abbrev homes (atSlot : Nat → Option Variable) : ScalarC.Homes :=
  ⟨fun i => (atSlot i).map Variable.place, fun _ => false⟩

def layout (w : Worker) := homes (w.vars[·]?)

def storage : Ty → Option CType
  | .word => some .u64
  | .fp p => some (carrier p)
  | _ => none

abbrev Signature (q : CheckedProc) (w : Worker) :=
  q.decl.args.map (storage ·.ty) = w.params.map (some ·.ty) ∧
  q.decl.locals.map (storage ·.ty) = w.locals.map (some ·.ty)

def failure (f : Fragment) := (f.branch.map Prod.snd).getD f.next

/-- Validate the success chain and all feasible refusal exits. -/
inductive Chain (w : Worker) : String → List Action → Prop where
  | done (site : w.fetch label = some (.ret true)) : Chain w label []
  | next (site : w.fetch label = some (.transfer f))
      (target : w.vars[dst]? = some var) (same : resultType op = some var.ty)
      (matched : Match (layout w) dst op f.next (failure f) f)
      (refusal : ScalarInstr.canTakeFailure op → w.fetch (failure f) = some (.ret false))
      (tail : Chain w f.next rest) : Chain w label ((dst, op) :: rest)

private def readChain {w : Worker} (labels : w.LabelIndex)
    (vars : Array Variable) (homes : ScalarC.Homes) (hv : vars = w.vars.toArray) (hh : homes = layout w) (label : String) :
    (actions : List Action) → Option (PLift (Chain w label actions))
  | [] => if site : labels.get label = some (.ret true) then some ⟨.done (labels.exact ▸ site)⟩ else none
  | (dst, op) :: tail => do
    match site : labels.get label with
    | some (.transfer f) =>
      let ⟨v, place⟩ ← (vars[dst]?).attach
      if h : resultType op = some v.ty ∧ Match homes dst op f.next (failure f) f ∧
          (ScalarInstr.canTakeFailure op → labels.get (failure f) = some (.ret false)) then
        let rest ← readChain labels vars homes hv hh f.next tail
        return ⟨.next (labels.exact ▸ site) (by simpa [hv] using place) h.1 (hh ▸ h.2.1)
          (labels.exact ▸ h.2.2) rest.down⟩
      else none
    | _ => none

def read (w : Worker) (label : String) (actions : List Action) : Option (PLift (Chain w label actions)) :=
  let vars := w.vars.toArray
  readChain w.labelIndex vars (homes (vars[·]?)) rfl (by simp [vars, layout]) label actions

abbrev Definition (u : C.TranslationUnit) (symbol : String) :=
  C.Scalar.Worker.DefinitionWith C.Floating.Parser.parseWorker u.definitions symbol

def locate? (u : C.TranslationUnit) (symbol : String) : Option (Definition u symbol) :=
  C.Scalar.Worker.locateWith C.Floating.Parser.parseWorker symbol u.definitions

end Workers

end Vive.Core.Native.FloatingC
