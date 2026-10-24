import Colang.Resource
import Colang.Kernel

/-!
A source call names lexical owner slots and subranges. It cannot supply allocation
identities. The type environment contains optional lengths. These are the lengths
of the allocated, writable word arrays in the current owner slots. They can be
static, or obtained by a checked branch before a call. Calls are synchronous here.
-/
namespace Colang.Call

open Colang.Memory Colang.Resource

structure Window where
  slot : Nat
  start : Nat
  len : Nat
  deriving Repr

def Window.span (w : Window) (root : Nat) : Span := ⟨root, w.start, w.len⟩

def Window.fits (w : Window) (lengths : Nat → Option Nat) : Bool :=
  (lengths w.slot).any fun cap => decide (w.start + w.len ≤ cap)

structure Args (reads scalars : Nat) where
  dst : Window
  src : Fin reads → Window
  scalar : Fin scalars → UInt32

/-- The checker sees slot identities, not heap addresses. Overlapping inputs are OK. -/
def admits (a : Args r s) (lengths : Nat → Option Nat) : Bool :=
  a.dst.fits lengths &&
    decide (∀ i, (a.src i).fits lengths = true ∧ a.dst.len ≤ (a.src i).len ∧
      (a.dst.span a.dst.slot).disjoint ((a.src i).span (a.src i).slot))

def owner (m : Machine) (slot : Nat) : Option Owner := (m.slots[slot]?).join

def lengths (m : Machine) (sizes : Layout) (slot : Nat) : Option Nat := do
  let o ← owner m slot
  sizes[o.id]?

/-- Off-domain slots receive a sentinel; admission proves no emitted access uses it. -/
def root (m : Machine) (slot : Nat) : Nat :=
  ((owner m slot).map Owner.id).getD m.nextId

def frame (m : Machine) (a : Args r s) : Kernel.Frame where
  ptr
    | 0 => a.dst.span (root m a.dst.slot)
    | i+1 => if h : i < r then
        let w := a.src ⟨i, h⟩
        w.span (root m w.slot)
      else a.dst.span (root m a.dst.slot)
  arg i := if h : i < s then a.scalar ⟨i, h⟩ else 0

private theorem backed {m : Machine} {w : Window} {sizes : Layout}
    (h : w.fits (lengths m sizes) = true) :
    ∃ o, m.slots[w.slot]? = some (some o) ∧ root m w.slot = o.id ∧
      (w.span o.id).fits sizes := by
  cases hs : m.slots[w.slot]? with
  | none => simp [Window.fits, lengths, owner, hs] at h
  | some x =>
    cases x with
    | none => simp [Window.fits, lengths, owner, hs] at h
    | some o =>
      refine ⟨o, rfl, by simp [root, owner, hs], ?_⟩
      cases hc : sizes[o.id]? with
      | none => simp [Window.fits, lengths, owner, hs, hc] at h
      | some cap =>
        simpa [Window.fits, lengths, owner, hs, Span.fits, Window.span, hc] using h

/-- Unique ownership turns *distinct local variables* into disjoint heap roots.
    Without this premise two aliases in distinct slots would fool the source check. -/
theorem admits_safe {m : Machine} (good : Accounted m) (a : Args r s) (sizes : Layout)
    (ok : admits a (lengths m sizes) = true) : Kernel.CheckedCall r (frame m a) sizes := by
  simp only [admits, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨d, hd, hroot, hfit⟩ := backed ok.1
  constructor
  · intro i
    obtain ⟨x, hx, hsrc, _⟩ := backed (ok.2 i).1
    have sep := (ok.2 i).2.2
    have hdif : a.dst.slot ≠ (a.src i).slot → d.id ≠ x.id :=
      slot_ids_ne good hd hx
    simp only [frame, dif_pos i.isLt, hroot, hsrc, Window.span]
    refine ⟨(ok.2 i).2.1, ?_⟩
    unfold Span.disjoint at *
    simp only [Window.span] at sep
    rcases sep with h | h
    · exact Or.inl (hdif h)
    · exact Or.inr h
  · simpa [frame, hroot] using hfit
  · intro i
    obtain ⟨x, _, hsrc, hx⟩ := backed (ok.2 i).1
    simpa [frame, i.isLt, hsrc] using hx

/-- A checked caller's view-based source computation agrees at every written word
    with sequential stores on the physical heap. The live-backing and alias
    preconditions come from slot typing. The closed raw-pointer ABI is downstream. -/
theorem admitted_run {m : Machine} (good : Accounted m) (a : Args r s) (sizes : Layout)
    (ok : admits a (lengths m sizes) = true) (body : Kernel.Lane r s) (h : Kernel.Heap)
    (i : Nat) (hi : i < a.dst.len) :
    let f := frame m a
    Kernel.run body.lower f h a.dst.len ((f.ptr 0).addr i) = Kernel.result body f h i :=
  Kernel.run_refines body _ h (admits_safe good a sizes ok).callable (Nat.le_refl _) hi

end Colang.Call
