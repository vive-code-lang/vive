-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.C.Scalar.Foreign.Stage
import Vive.Core.Reference.Provider.Ownership

/-!
# Word ABI of a synchronous external provider

The host receives an ordered array of mathematical words, with vacant
positions for its output pointers, and its own state. A response names
the exit and initialized staged outputs. The caller observes only the
positions its declaration promises on that exit. The host may change
its own state. Scalar slots grant no access to Reference heap objects.
-/
namespace Vive.Core.Native.External
variable (fits : Proc → Slot → Bool) (signature : Proc → α)

abbrev Direct (d : Proc) :=
  d.args.all (fits d) ∧ Reference.Provider.direct d ∧ d.callback.isNone ∧ d.cCall?.isNone

def Index (α : Type) := Analysis.Associations String α

instance : CoeFun (Index α) (fun _ => String → Option α) :=
  ⟨Analysis.Associations.lookup⟩

/-- Select the first direct declaration of each host symbol. -/
@[specialize] def catalog (p : Checked) : Index α :=
  Analysis.Associations.ofList <| p.procs.filterMap fun q =>
    match q.decl.nativeLeaf with
    | some (.external name) => if Direct fits q.decl then some (name,signature q.decl) else none
    | _ => none

/-- Check each source declaration against the same prepared registry. -/
def Every (check : β → Proc → Prop) (reg : β) (p : Checked) :=
  ∀ q ∈ p.procs, check reg q.decl

@[specialize] instance [∀ r, DecidablePred (check r)] : Decidable (Every check reg p) := by
  unfold Every; infer_instance

/-- A host symbol present in the registry must have the same ABI at every declaration. -/
@[inline] def agrees [DecidableEq α] (reg : String → Option α) (d : Proc) :=
  match d.nativeLeaf with
  | some (.external name) => (reg name).all fun abi => decide (abi = signature d ∧ Direct fits d)
  | _ => true

abbrev Covers [DecidableEq α] := Every fun reg d => agrees fits signature reg d

end Vive.Core.Native.External

namespace Vive.Core.Native.ScalarC.Hosted
open Reference
open Vive.C.Scalar.Foreign (Reply Host)

structure Port where
  initial : Bool
  success : Bool
  refusal : Bool
  deriving DecidableEq, Repr

def Port.of (d : Proc) (s : Slot) : Port := ⟨s.live,d.liveOnExit true s,d.liveOnExit false s⟩
def Port.live (port : Port) (ok : Bool) := if ok then port.success else port.refusal
def Port.write (port : Port) (ok : Bool) := !port.initial && port.live ok

abbrev Ports := List Port
def ports (d : Proc) : Ports := d.args.map (Port.of d)
private def indexedPorts (d : Proc) : Ports :=
  d.withExitMasks d.args.length fun yes no =>
    d.args.map fun s => ⟨s.live,yes s.name,no s.name⟩

@[csimp] private theorem ports_eq : ports = indexedPorts := rfl

abbrev Catalog := String → Option Ports

private abbrev word (_ : Proc) (a : Slot) := a.ty == .word
abbrev Direct := External.Direct word
abbrev catalog := External.catalog word ports
abbrev Covers := External.Covers word ports

def positions (ps : Ports) := ps.zipIdx.map fun (v,i) => if v.initial then some i else none

def read (s : Slots) (i : Nat) : Option UInt64 :=
  match (s[i]?).join with
  | some (.word x) => some x
  | _ => none

def arguments (ps : Ports) (s : Slots) : Array (Option UInt64) :=
  ((positions ps).map (·.bind (read s))).toArray

def staged (n : Nat) (r : Reply) : Slots :=
  Array.ofFn fun i : Fin n => (r.get i).map Value.word

def produce (ps : Ports) (s : Slots) (reply : Reply) : Slots :=
  Array.ofFn fun i : Fin ps.length =>
    let v := ps[i]
    if v.live reply.ok then if v.initial then s[i.val]! else (reply.get i).map Value.word else none

def Writes (ps : Ports) (r : Reply) := ∀ (i : Nat) v, ps[i]? = some v → v.write r.ok → (r.get i).isSome

/-- Required host behavior. Unpublished outputs may be left vacant. -/
def Supplies (registry : Catalog) (service : Host σ) :=
  ∀ name args state reply final ps, registry name = some ps → service name args state reply final → Writes ps reply

/-- Reference's interpretation of the same host request and response. -/
def oracle (registry : Catalog) (service : Host σ) : Provider.Oracle σ
  | .external name, args, m, state, out, final =>
    ∃ ps reply, registry name = some ps ∧ service name (arguments ps args) state reply final ∧
      out = ⟨reply.ok,produce ps args reply,m⟩
  | _, _, _, _, _, _ => False

end Vive.Core.Native.ScalarC.Hosted
