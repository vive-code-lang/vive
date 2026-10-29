import Vive.Values.Check.Resolve
import Vive.Values.ByteRanges

/-! A synchronous call inherits a compatible set of byte loans from its caller.
    Other argument types may occur anywhere in the complete argument list. -/
namespace Vive.Values.ByteRanges

open Vive.Memory
open scoped List

/-- The typed-storage formal for a requested byte permission. -/
def byteTy : Mode → Ty
  | .read => .bytes
  | .write => .mutbytes

/-- A byte call keeps the original extent and selects the formal's access mode. -/
def callLoan (frame : Nat → View) (i : Nat) (mode : Mode) : Loan :=
  { (frame i).loan with mode }

/-- The native emitter introduces a read-only descriptor exactly for a downgrade. -/
theorem read_descriptor (actual formal : Mode) :
    (byteTy actual).reborrowsAs (byteTy formal) = decide (actual = .write ∧ formal = .read) := by
  cases actual <;> cases formal <;> rfl

private theorem checked_mode {actual formal : Mode}
    (ok : (byteTy formal).acceptsCallArg (byteTy actual) = true) :
    actual = .write ∨ formal = .read := by
  cases actual <;> cases formal <;> first | exact Or.inl rfl | exact Or.inr rfl | cases ok

private theorem repeated_reader {mode : Mode} {indices : List Nat} {i : Nat}
    (ok : ((byteTy mode).requiresUniqueActual && indices.count i > 1) = false)
    (twice : 2 ≤ indices.count i) : mode = .read := by
  cases mode with
  | read => rfl
  | write =>
    change (true && decide (indices.count i > 1)) = false at ok
    simp [show indices.count i > 1 by omega] at ok

private theorem actual_isByte {ty : Ty} {mode : Mode}
    (ok : (byteTy mode).acceptsCallArg ty = true) : ty.isByteView = true := by
  cases mode <;> cases ty <;> first | rfl | cases ok

/-- The argument builder preserves every actual slot, in order, once the
    call resolver has checked its arity. This is independent of substitution. -/
theorem callArguments_slots {indices : List Nat} {formals : List Slot} (bindings : List (String × Ty))
    (arity : indices.length = formals.length) :
    (callArguments indices formals bindings).map Prod.fst = indices := by
  induction indices generalizing formals with
  | nil => rfl
  | cons i rest ih =>
    cases formals with
    | nil => simp at arity
    | cons f fs =>
      simp only [List.length_cons, Nat.succ.injEq] at arity
      simpa [callArguments] using congrArg (List.cons i) (ih arity)

/-- Every byte formal in a checked call reborrows its actual, and every two
    positional byte formals are compatible. Other formals can occur anywhere.
    The caller supplies the existing typed, compatible loans. `callArguments_slots`
    supplies the positional equality for the list produced by the compiler. -/
theorem checked_call_loans (d : Proc) (indices : List Nat) (args : List (Nat × Ty))
    (slots : args.map Prod.fst = indices) (checked : checkCallArgs d indices args = .ok ())
    (frame : Nat → View)
    (typed : ∀ i, d.slots[i]!.ty.isByteView = true → d.slots[i]!.ty = byteTy (frame i).mode)
    (parents : ∀ i j, i ≠ j → d.slots[i]!.ty.isByteView = true → d.slots[j]!.ty.isByteView = true →
      (frame i).loan.compatible (frame j).loan) :
    (∀ a ∈ args, ∀ m, a.2 = byteTy m → (callLoan frame a.1 m).reborrow (frame a.1).loan) ∧
    args.Pairwise fun a b => ∀ x y, a.2 = byteTy x → b.2 = byteTy y →
      (callLoan frame a.1 x).compatible (callLoan frame b.1 y) := by
  have admit (a : Nat × Ty) (member : a ∈ args) (m : Mode) (formal : a.2 = byteTy m) :=
    checkCallArg_admitted (formal ▸ checkCallArgs_member checked a member)
  have inheritLoan (a) (member : a ∈ args) (m) (formal : a.2 = byteTy m) :
      (callLoan frame a.1 m).reborrow (frame a.1).loan := by
    have ok := (admit a member m formal).2
    rw [typed a.1 (actual_isByte ok)] at ok
    exact ⟨by simp [callLoan, View.loan, Span.within], checked_mode ok⟩
  refine ⟨inheritLoan, List.pairwise_iff_forall_sublist.mpr ?_⟩
  intro a b pair x y left right
  have ha : a ∈ args := pair.subset (by simp)
  have hb : b ∈ args := pair.subset (by simp)
  have ca := admit a ha x left
  have cb := admit b hb y right
  by_cases same : a.1 = b.1
  · have repeated : List.replicate 2 a.1 <+ indices := by
      simpa [same, List.replicate_succ, slots] using pair.map Prod.fst
    have twice := List.le_count_iff_replicate_sublist.mpr repeated
    exact Or.inr ⟨repeated_reader ca.1 twice, repeated_reader cb.1 (same ▸ twice)⟩
  · exact Loan.compatible_reborrow (parents _ _ same (actual_isByte ca.2) (actual_isByte cb.2))
      (inheritLoan a ha x left) (inheritLoan b hb y right)

/-- A transfer between two byte parameters inherits separation when its destination
    is exclusive. Using the same mutable parameter twice gives no such fact. -/
def separateArgs (d : Proc) (src dst : Nat) : Bool :=
  match d.args[src]?, d.args[dst]? with
  | some a, some b => src != dst && a.ty.isByteView && b.ty == .mutbytes
  | _, _ => false

/-- Admitted whole arguments, including reborrowed windows, have compatible loans.
    Every in-bounds pair of subranges selected for a transfer is therefore disjoint. -/
theorem separateArgs_subspans (d : Proc) (frame : Nat → View) {s t : Span}
    (typed : ∀ i a, d.args[i]? = some a → a.ty.isByteView = true → a.ty = byteTy (frame i).mode)
    (loans : ∀ i j a b, i ≠ j → d.args[i]? = some a → d.args[j]? = some b →
      a.ty.isByteView = true → b.ty.isByteView = true → (frame i).loan.compatible (frame j).loan)
    (apart : separateArgs d src dst = true)
    (hs : s.within (frame src).loan.span) (ht : t.within (frame dst).loan.span) : s.disjoint t := by
  cases ha : d.args[src]? with
  | none => simp [separateArgs, ha] at apart
  | some a =>
    cases hb : d.args[dst]? with
    | none => simp [separateArgs, ha, hb] at apart
    | some b =>
      simp [separateArgs, ha, hb] at apart
      obtain ⟨⟨ne, read⟩, write⟩ := apart
      have view : b.ty.isByteView = true := by rw [write]; rfl
      have mode := typed dst b hb view
      have exclusive : (frame dst).mode = .write := by
        cases h : (frame dst).mode <;> simp_all [byteTy]
      have pair := loans src dst a b ne ha hb read view
      exact Span.disjoint_subspans (pair.resolve_right (by simp [View.loan, exclusive])) hs ht

end Vive.Values.ByteRanges
