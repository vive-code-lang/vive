import Vive.Core.IR.Program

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
  | .view true t => some (.view false t)
  | _ => none

def Ty.reborrowsAs (actual formal : Ty) : Bool :=
  actual.sharedView?.any (· == formal)

theorem Ty.sharedView_cases (h : Ty.sharedView? actual = some formal) :
    (actual = .mutbytes ∧ formal = .bytes) ∨
    ∃ t, actual = .view true t ∧ formal = .view false t := by
  unfold Ty.sharedView? at h
  split at h
  · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inr ⟨_, rfl, (Option.some.inj h).symm⟩
  · cases h

/-- A shared formal may borrow a matching exclusive view. -/
def Ty.acceptsCallArg (formal actual : Ty) : Bool :=
  actual == formal || actual.reborrowsAs formal

/-- A byte result may originate at a typed window. The projecting
    instruction establishes the byte layout and the actual bounds. -/
def Ty.acceptsByteOrigin (target parent : Ty) : Bool :=
  parent.isWindow && (!target.isExclusiveView || parent.isExclusiveView)

theorem Ty.acceptsCallArg_iff (formal actual : Ty) :
    formal.acceptsCallArg actual = true ↔ actual = formal ∨ actual.sharedView? = some formal := by
  unfold Ty.acceptsCallArg Ty.reborrowsAs
  cases actual.sharedView? <;> simp

theorem Ty.byteView_actual (parent : Ty.isByteView dst) (ok : Ty.acceptsCallArg dst t) : t.isByteView := by
  rcases (Ty.acceptsCallArg_iff _ _).mp ok with rfl | shared
  · exact parent
  rcases Ty.sharedView_cases shared with ⟨rfl,_⟩ | ⟨_,_,rfl⟩
  · rfl
  · contradiction

/-- A native region lends its editable window through the one named edit.
    Other declarations must derive returned windows from incoming windows. -/
def Proc.regionLender (d : Proc) (view owner : Slot) : Bool :=
  d.isRegion && view.ty.isExclusiveView && view.exactRoot? == some owner.name &&
    decide (owner.methodMode = .edit) && (owner.ty matches .named ..)

theorem Proc.regionLender_iff {d : Proc} {view owner : Slot} : d.regionLender view owner ↔
    (∃ addr size, d.nativeLeaf = some (.region addr size)) ∧ view.ty.isExclusiveView ∧
      view.exactRoot? = some owner.name ∧ owner.methodMode = .edit ∧ (∃ n ts, owner.ty = .named n ts) := by
  simp only [regionLender,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]
  have provider : d.isRegion ↔ ∃ addr size, d.nativeLeaf = some (.region addr size) := by
    unfold isRegion; split <;> simp_all
  rw [provider]
  split <;> simp_all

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
