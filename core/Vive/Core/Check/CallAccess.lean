import Vive.Core.IR.Program

/-! Call permissions for whole slots and projected byte windows. -/
namespace Vive.Core

/-- Only a dense, initialized octet sequence can back a byte descriptor.
    A reference or slice never grants write permission. -/
def Ty.lendsOctets : Ty → Ty → Bool
  | .buf .octet, .bytes | .buf .octet, .mutbytes
  | .ref (.buf .octet), .bytes | .slice .octet, .bytes => true
  | _, _ => false

/-- An exclusive byte view can be lent to a read-only formal for a call. -/
def Ty.reborrowsAs : Ty → Ty → Bool
  | .mutbytes, .bytes => true
  | _, _ => false

/-- Byte parameters admit either shared access or exclusive access according
    to the formal. All other formals require the exact type. -/
def Ty.acceptsCallArg (formal actual : Ty) : Bool := match formal with
  | .bytes => actual.isByteView
  | .mutbytes => (actual matches .mutbytes)
  | _ => actual == formal

/-- Repeated scalar positions also require a read-only body in ScalarInputs.checkCalls. -/
def Ty.requiresUniqueActual : Ty → Bool
  | .bytes | .boolean | .word | .octet | .integer _ | .fp _ => false
  | _ => true

-- Generate the equations here so importing proofs can reuse this module's matcher.
attribute [local simp] Ty.requiresUniqueActual

/-- A transfer between two byte parameters inherits separation when its destination
    is exclusive. Using the same mutable parameter twice gives no such fact. -/
def ByteRanges.separateArgs (d : Proc) (src dst : Nat) : Bool :=
  match d.args[src]?, d.args[dst]? with
  | some a, some b => src != dst && a.ty.isByteView && b.ty == .mutbytes
  | _, _ => false

/-- A prefix ends exactly at its count, even when the caller supplies that count. -/
def windowBefore (start count next : Arg) : Bool :=
  decide (start = .lit 0 ∧ count = next) || match start, count, next with
  | .lit a, .lit n, .lit b => decide (a.toNat + n.toNat ≤ b.toNat)
  | _, _, _ => false

def windowsApart : Option CallWindow → Option CallWindow → Bool
  | some a, some b => decide (a.count = .lit 0 ∨ b.count = .lit 0) ||
    windowBefore a.start a.count b.start || windowBefore b.start b.count a.start
  | some w, none | none, some w => decide (w.count = .lit 0)
  | none, none => false

/-- The second window's start check already validates the whole prefix.
    Only a non-prefix can supply this check, so two windows never rely on each other. -/
def CallRange.needsBounds (w : CallWindow) (args : List Nat) (windows : List CallWindow) : Bool :=
  if w.start != .lit 0 then true else
    match args[w.position]? with
    | none => true
    | some parent => !windows.any fun v =>
      args[v.position]? == some parent && v.start == w.count && v.start != .lit 0

structure WindowActual where
  slot : Nat
  formal : Ty
  window : Option CallWindow

/-- Repeated byte views must share read access or have disjoint half-open ranges.
    The body check separately certifies repeated scalar inputs. -/
def WindowActual.compatible (a b : WindowActual) : Bool :=
  a.slot != b.slot || (a.formal.isScalar && b.formal.isScalar) || (a.formal.isByteView && b.formal.isByteView &&
    ((a.formal == .bytes && b.formal == .bytes) || windowsApart a.window b.window))

namespace CallWindow
export CallRange (needsBounds)
end CallWindow

end Vive.Core
