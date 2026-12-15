-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

abbrev Direct (d : Proc) := d.args.all (·.ty == .word) ∧ Provider.direct d ∧ d.callback.isNone ∧ d.cCall?.isNone

def catalog (source : Checked) : Catalog := fun name => source.procs.findSome? fun q =>
  match q.decl.nativeLeaf with
  | some (.external symbol) => if symbol = name ∧ Direct q.decl then some (ports q.decl) else none
  | _ => none

/-- A linked symbol has the same parameter and exit modes at every
    declaration where the source oracle can supply a response. -/
def Consistent (registry : Catalog) (q : CheckedProc) : Prop :=
  match q.decl.nativeLeaf with
  | some (.external sym) => registry sym = none ∨ registry sym = some (ports q.decl) ∧ Direct q.decl
  | _ => True

instance : Decidable (Consistent registry q) := by unfold Consistent; split <;> infer_instance
abbrev Covers (registry : Catalog) (p : Checked) := ∀ q ∈ p.procs, Consistent registry q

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
