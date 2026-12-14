import Vive.Core.IR.Declarations
import Vive.Core.IR.Operation
import Vive.Core.TypeBindings

/-! Call permissions for whole slots and projected byte windows. -/
namespace Vive.Core

/-- Raw bytes and typed u8 descriptors both index individual octets. -/
def Ty.isOctetView : Ty → Bool
  | .bytes | .mutbytes | .view _ .octet => true
  | _ => false

/-- A call keeps the element type or packed format of the descriptor. -/
def Ty.sameViewLayout : Ty → Ty → Bool
  | .view _ a, .view _ b => a == b
  | .packedBytes _ a, .packedBytes _ b => a == b
  | a, b => a.isOctetView && b.isOctetView

def Ty.lendsView (actual formal : Ty) :=
  actual.sameViewLayout formal && (!formal.isExclusiveView || actual.isExclusiveView)

def Ty.acceptsCallArg (formal actual : Ty) :=
  actual == formal || actual.lendsView formal

/-- An explicit raw projection may acquire or discard a scalar layout.
    A call or ordinary typed window preserves it. -/
def Ty.acceptsByteWindow (target parent : Ty) : Bool :=
  parent.isByteView && (!target.isExclusiveView || parent.isExclusiveView) &&
    (target.packedFormat?.isNone || parent.packedFormat?.isNone || target.packedFormat? == parent.packedFormat? ||
      (parent.packedFormat?.any PackedFormat.isPacket && !target.packedFormat?.any PackedFormat.isPacket))

/-- A whole loan keeps the descriptor's units and cannot strengthen access. -/
def Ty.acceptsWholeLoan (target parent : Ty) : Bool :=
  match target, parent with
  | .span, .span => true
  | .slice t, s => s.sliceElement? == some t
  | _, _ => (target.isByteView && target.acceptsByteWindow parent) || parent.lendsView target

private theorem Ty.octet_window (h : Ty.isOctetView t) : t.isWindow := by
  unfold isOctetView at h
  split at h <;> first | contradiction | rfl

theorem Ty.lends_windows (h : Ty.lendsView actual formal) : actual.isWindow ∧ formal.isWindow := by
  have same := (Bool.and_eq_true_iff.mp h).1
  unfold sameViewLayout at same
  split at same <;> try exact ⟨rfl,rfl⟩
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp same
  exact ⟨octet_window x,octet_window y⟩

theorem Ty.whole_types {dst src : Ty} (h : dst.acceptsWholeLoan src) :
    (dst.isWindow ∧ src.isWindow) ∨ (dst = .span ∧ src = .span) ∨
      ∃ elem, dst = .slice elem ∧ src.sliceElement? = some elem := by
  unfold Ty.acceptsWholeLoan at h
  split at h
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨_,rfl,eq_of_beq h⟩)
  · rcases Bool.or_eq_true_iff.mp h with bytes | loan
    · simp only [Ty.acceptsByteWindow,Bool.and_eq_true] at bytes
      exact .inl ⟨by simp [Ty.isWindow,bytes.1],by simp [Ty.isWindow,bytes.2.1.1]⟩
    · exact .inl (Ty.lends_windows loan).symm

@[simp] theorem Ty.carrier_isByteView (t : Ty) : t.byteCarrier.isByteView = t.isByteView := by
  cases t <;> try rfl
  case packedBytes w f => cases w <;> rfl

/-- References and direct octet slices precede byte tables in inference. -/
def Ty.directByteRoot (t : Ty) := t matches .ref _ | .slice .octet

/-- A slice can retain the inline octets or allocations of a selected row. -/
def Ty.storedByteRoot (t : Ty) := t.directByteRoot || match t with
  | .slice row => (row matches .array .. | .named .. | .buf _ | .compact _ | .cell _ | .slots _)
  | _ => false

/-- Shared descriptors that interpret the existing octets of storage. -/
def Ty.readsOctets (t : Ty) := t matches .bytes | .view false .octet | .packedBytes false _

/-- A read-only projection can retain the lender’s octets through its loan. -/
def Ty.sharesOctets (source target : Ty) : Bool :=
  target.readsOctets && (inline source.sliceElement?).any (· == .octet)

def Ty.isLoanResult (ty : Ty) : Bool := (ty matches .ref _ | .slice _) || ty.isWindow

/-- Which borrowed inputs can back this result. The projecting operation
    separately checks the actual element type, bounds and permission. -/
def Ty.acceptsLoanOrigin (target parent : Ty) : Bool :=
  if target.isWindow then
    (parent.isWindow && (!target.isExclusiveView || parent.isExclusiveView)) ||
      (target.readsOctets && (parent.storedByteRoot || parent == .slice .bytes))
  else parent matches .ref _ | .slice _

/-- A slice reborrows shared inputs. A window can also name a local
    lender. The operation issuing the loan checks the actual origin. -/
abbrev Slot.windowLenders (s : Slot) (args : List Slot) (lookup : String → Option Slot) : Bool :=
  (s.ty.isWindow || s.ty matches .slice _) && !s.live && !args.any (·.name == s.name) &&
    s.roots.all fun n =>
      (args.find? (·.name == n)).any (fun a => a.live && s.ty.acceptsLoanOrigin a.ty) ||
      (s.ty.isWindow && (lookup n).any (s.ty.acceptsLoanOrigin ·.ty))

def Slot.localWindow (s : Slot) (args locals : List Slot) : Bool :=
  s.windowLenders args fun n => locals.find? (·.name == n)

/-- A product can retain an allocation through its fields. Inline C objects
    and scoped positions can lend temporary storage that ends with the frame. -/
@[specialize] def Ty.isWindowOwner (ty : Ty) (find : String → Option Record) : Bool :=
  match ty with
  | .named name _ => (find name).any fun r =>
      !r.reprC && !r.isScoped && !r.derives.contains .duplicate && r.cases.isEmpty && r.vtable.isEmpty
  | _ => false

/-- Region providers create windows. Checked workers can return a window
    derived from the same retained edit, including through a product field. -/
def Proc.regionLender (d : Proc) (find : String → Option Record) (view owner : Slot) : Bool :=
  view.ty.isWindow && view.exactRoot? == some owner.name && decide (owner.methodMode = .edit) &&
    (if d.isRegion then view.ty.isExclusiveView && (owner.ty matches .named ..)
     else owner.ty.isWindowOwner find)

/-- Repeated scalar positions also require a read-only body in ScalarInputs.checkCalls. -/
def Ty.requiresUniqueActual (t : Ty) := !(t.isScalar || t.isSharedView)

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

/-- Repeated views must share read access or have disjoint half-open ranges.
    The body check separately certifies repeated scalar inputs. -/
def WindowActual.compatible (a b : WindowActual) : Bool :=
  a.slot != b.slot || (a.formal.isScalar && b.formal.isScalar) || (a.formal.isView && b.formal.isView &&
    ((!a.formal.isExclusiveView && !b.formal.isExclusiveView) || windowsApart a.window b.window))

namespace CallWindow
export CallRange (needsBounds)
end CallWindow

end Vive.Core
