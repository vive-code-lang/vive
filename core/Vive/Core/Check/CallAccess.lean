import Vive.Core.IR.Declarations
import Vive.Core.IR.Operation

/-! Call permissions for whole slots and projected byte windows. -/
namespace Vive.Core

/-- Only a dense, initialized octet sequence can back a byte descriptor.
    A reference or slice never grants write permission. -/
def Ty.lendsOctets : Ty → Ty → Bool
  | .buf .octet, .bytes | .buf .octet, .mutbytes
  | .ref (.buf .octet), .bytes | .slice .octet, .bytes => true
  | _, _ => false

/-- A shared call loan preserves the backing storage, element type and extent. -/
def Ty.sharedView? : Ty → Option Ty
  | .mutbytes => some .bytes
  | .packedBytes true f => some (.packedBytes false f)
  | .view true t => some (.view false t)
  | _ => none

def Ty.reborrowsAs (actual formal : Ty) : Bool :=
  actual.sharedView?.any (· == formal)

theorem Ty.sharedView_cases (h : Ty.sharedView? actual = some formal) :
    (∃ fmt, actual = Ty.bytesOf true fmt ∧ formal = Ty.bytesOf false fmt) ∨
    ∃ t, actual = .view true t ∧ formal = .view false t := by
  unfold Ty.sharedView? at h
  split at h
  · exact .inl ⟨none, rfl, (Option.some.inj h).symm⟩
  · exact .inl ⟨some _, rfl, (Option.some.inj h).symm⟩
  · exact .inr ⟨_, rfl, (Option.some.inj h).symm⟩
  · cases h

/-- A shared formal may borrow a matching exclusive view. -/
def Ty.acceptsCallArg (formal actual : Ty) : Bool :=
  actual == formal || actual.reborrowsAs formal

/-- An explicit raw projection may acquire or discard a scalar layout.
    A call or ordinary typed window preserves it. -/
def Ty.acceptsByteWindow (target parent : Ty) : Bool :=
  parent.isByteView && (!target.isExclusiveView || parent.isExclusiveView) &&
    (target.packedFormat?.isNone || parent.packedFormat?.isNone || target.packedFormat? == parent.packedFormat? ||
      (parent.packedFormat?.any PackedFormat.isPacket && !target.packedFormat?.any PackedFormat.isPacket))

@[simp] theorem Ty.carrier_isByteView (t : Ty) : t.byteCarrier.isByteView = t.isByteView := by
  cases t <;> try rfl
  case packedBytes w f => cases w <;> rfl

/-- A shared reference may hold an octet array or a nested allocation. -/
def Ty.storedByteRoot (t : Ty) := t matches .ref _ | .slice .octet

/-- A read-only projection can retain the lender’s octets through its loan. -/
def Ty.sharesOctets (source target : Ty) : Bool :=
  (target == .bytes || target == .view false .octet) &&
    (source matches .slice .octet | .ref (.buf .octet) | .ref (.array _ .octet) | .buf .octet | .array _ .octet)

/-- A byte result may originate at a typed window. The projecting
    instruction establishes the byte layout and the actual bounds. -/
def Ty.acceptsByteOrigin (target parent : Ty) : Bool :=
  (parent.isWindow && (!target.isExclusiveView || parent.isExclusiveView)) ||
    (target == .bytes && parent.storedByteRoot)

def Ty.isLoanResult (ty : Ty) : Bool := (ty matches .ref _ | .slice _) || ty.isWindow

/-- Which borrowed inputs can back this result. The projecting operation
    separately checks the actual element type, bounds and permission. -/
def Ty.acceptsLoanOrigin (target parent : Ty) : Bool :=
  if target.isTypedView then
    parent == target || (if target.isExclusiveView then parent.byteCarrier == .mutbytes else parent.isByteView)
  else if target.isByteView then target.acceptsByteOrigin parent else parent matches .ref _ | .slice _

/-- A named slice reborrows the original shared inputs. A byte window
    keeps its immediate parents and can also name a local reference. -/
abbrev Slot.sharedWindow (s : Slot) (args : List Slot) (localRef : String → Bool) : Bool :=
  (s.ty matches .bytes | .slice _) && !s.live && !args.any (·.name == s.name) &&
    s.roots.all fun n =>
      (args.find? (·.name == n)).any (fun a =>
        a.live && !a.ty.isExclusiveView && s.ty.acceptsLoanOrigin a.ty) ||
      (s.ty == .bytes && localRef n)

def Slot.localWindow (s : Slot) (args locals : List Slot) : Bool :=
  s.sharedWindow args fun n => locals.any fun a => a.name == n && (a.ty matches .ref _)

theorem Ty.acceptsCallArg_iff (formal actual : Ty) :
    formal.acceptsCallArg actual = true ↔ actual = formal ∨ actual.sharedView? = some formal := by
  unfold Ty.acceptsCallArg Ty.reborrowsAs
  cases actual.sharedView? <;> simp

theorem Ty.byteView_actual (parent : Ty.isByteView dst) (ok : Ty.acceptsCallArg dst t) : t.isByteView := by
  rcases (Ty.acceptsCallArg_iff _ _).mp ok with rfl | shared
  · exact parent
  rcases Ty.sharedView_cases shared with ⟨fmt,rfl,_⟩ | ⟨_,_,rfl⟩
  · cases fmt <;> rfl
  · contradiction

theorem Ty.byteWindow_parent (ok : Ty.acceptsByteWindow dst t) : t.isByteView :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

/-- A product can retain an allocation through its fields. Inline C objects
    and scoped positions can lend temporary storage that ends with the frame. -/
def Ty.isWindowOwner (ty : Ty) (records : List Record) : Bool :=
  match ty with
  | .named name _ => (findDecl? records Record.name name).any fun r =>
      !r.reprC && !r.isScoped && !r.derives.contains .duplicate && r.cases.isEmpty && r.vtable.isEmpty
  | _ => false

/-- Region providers create windows. Checked workers can return a window
    derived from the same retained edit, including through a product field. -/
def Proc.regionLender (d : Proc) (records : List Record) (view owner : Slot) : Bool :=
  view.ty.isWindow && view.exactRoot? == some owner.name && decide (owner.methodMode = .edit) &&
    (if d.isRegion then view.ty.isExclusiveView && (owner.ty matches .named ..)
     else owner.ty.isWindowOwner records)

theorem Proc.regionLender_window {d : Proc} (h : d.regionLender records view owner) : view.ty.isWindow :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1

/-- Repeated scalar positions also require a read-only body in ScalarInputs.checkCalls. -/
def Ty.requiresUniqueActual : Ty → Bool
  | .bytes | .packedBytes false _ | .boolean | .word | .octet | .integer _ | .fp _ => false
  | _ => true

-- Generate the equations here so importing proofs can reuse this module's matcher.
attribute [local simp] Ty.requiresUniqueActual

/-- A transfer between two byte parameters inherits separation when its destination
    is exclusive. Using the same mutable parameter twice gives no such fact. -/
def ByteRanges.separateArgs (d : Proc) (src dst : Nat) : Bool :=
  match d.args[src]?, d.args[dst]? with
  | some a, some b => src != dst && a.ty.isByteView && b.ty.byteCarrier == .mutbytes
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
    ((a.formal.byteCarrier == .bytes && b.formal.byteCarrier == .bytes) || windowsApart a.window b.window))

namespace CallWindow
export CallRange (needsBounds)
end CallWindow

end Vive.Core
