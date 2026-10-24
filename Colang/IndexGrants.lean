import Colang.Memory

/-!
Byte-level call admission for the LP64 frame indexer. The caller lends actual
live grants for the call. Every writable `size_t` occupies eight bytes.
The native adapter must preserve allocation identity, base alignment, object
provenance and the grants' exclusion of competing access.
-/
namespace Colang.IndexGrants
open Colang.Memory

inductive Port where
  | input | output | written | offset
  deriving DecidableEq, Repr

private def ports : List Port := [.input, .output, .written, .offset]
private theorem mem_ports (p : Port) : p ∈ ports := by cases p <;> decide

structure Args where
  src : Option Address
  out : Option Address
  written : Address
  offset : Address
  len : Nat
  cap : Nat
  deriving Repr

def Args.bytes (a : Args) : Port → Nat
  | .input => a.len
  | .output => 8 * a.cap
  | .written | .offset => 8

def Args.ptr (a : Args) : Port → Option Address
  | .input => a.src
  | .output => a.out
  | .written => some a.written
  | .offset => some a.offset

private def Port.mode : Port → Mode
  | .input => .read
  | _ => .write

def Args.span (a : Args) (p : Port) : Option Span :=
  (a.ptr p).map fun addr => ⟨addr.1, addr.2, a.bytes p⟩

private def authorized (sizes : Layout) (issued : List Loan) (a : Args) (p : Port) : Prop :=
  match a.span p with
  | none => a.bytes p = 0
  | some s => s.len < 2^64 ∧ (p = .input ∨ s.start % 8 = 0) ∧
    ∃ g ∈ issued, g.span.fits sizes ∧ (Loan.mk s p.mode).reborrow g

private instance (sizes issued a p) : Decidable (authorized sizes issued a p) := by
  unfold authorized; split <;> infer_instance

private def separate (a : Args) (p q : Port) : Prop :=
  match a.span p, a.span q with
  | some s, some t => s.disjoint t
  | _, _ => True

private instance (a p q) : Decidable (separate a p q) := by
  unfold separate; split <;> infer_instance

/-- The input may share an allocation with an output when their actual byte
ranges do not overlap. Empty slices may have null pointers. Both result
words always require writable storage. -/
def check (sizes : Layout) (issued : List Loan) (a : Args) : Bool :=
  decide (∀ p ∈ ports, authorized sizes issued a p ∧
    ∀ q ∈ ports, p ≠ q → separate a p q)

private def Port.action : Port → UInt8 → Action
  | .input, _ => .load
  | _, v => .store v.toNat

def Args.eventAt (a : Args) (p : Port) (i : Nat) (v : UInt8) : Option Event :=
  (a.span p).map fun s => ⟨s.addr i, p.action v⟩

def ByteSafe (sizes : Layout) (issued : List Loan) (a : Args) (p : Port) (i : Nat)
    (v : UInt8) : Prop :=
  ∃ e g, a.eventAt p i v = some e ∧ g ∈ issued ∧ g.covers e ∧
    ∀ mem, step? sizes mem e = some (e.perform mem)

private theorem span_length {a : Args} {p : Port} {s : Span} (hit : a.span p = some s) :
    s.len = a.bytes p := by
  unfold Args.span at hit
  cases eq : a.ptr p <;> simp_all
  subst s; rfl

theorem extent_fits {sizes issued a} (ok : check sizes issued a = true) (p : Port) :
    a.bytes p < 2^64 := by
  have auth := ((of_decide_eq_true ok) p (mem_ports p)).1
  cases hs : a.span p with
  | none => simp [authorized, hs] at auth; simp [auth]
  | some s =>
    simp only [authorized, hs] at auth
    exact span_length hs ▸ auth.1

theorem byteSafe {sizes issued a} (ok : check sizes issued a = true) {p : Port} {i : Nat}
    (hi : i < a.bytes p) (v : UInt8) : ByteSafe sizes issued a p i v := by
  have auth := ((of_decide_eq_true ok) p (mem_ports p)).1
  cases hs : a.span p with
  | none => simp [authorized, hs] at auth; omega
  | some s =>
    obtain ⟨_, _, g, issuedG, live, sub⟩ := (by simpa [authorized, hs] using auth)
    let e : Event := ⟨s.addr i, p.action v⟩
    have mode : (p.action v).mode = p.mode := by cases p <;> rfl
    have inside : (Loan.mk s p.mode).covers e :=
      ⟨i, (span_length hs).symm ▸ hi, rfl, by
        change p.mode = .write ∨ (p.action v).mode = .read
        rw [mode]
        cases p.mode <;> simp⟩
    have covered := Loan.reborrow_covers sub inside
    exact ⟨e, g, by simp [Args.eventAt, hs, e], issuedG, covered, fun m => event_noFault m live covered⟩

theorem input_noFault {sizes issued a} (ok : check sizes issued a = true) {i : Nat}
    (hi : i < a.len) : ByteSafe sizes issued a .input i 0 := byteSafe ok hi 0

theorem output_noFault {sizes issued a} (ok : check sizes issued a = true) {i b : Nat}
    (hi : i < a.cap) (hb : b < 8) (v : UInt8) :
    ByteSafe sizes issued a .output (8*i+b) v :=
  byteSafe ok (by change 8*i+b < 8*a.cap; omega) v

theorem metadata_noFault {sizes issued a} (ok : check sizes issued a = true) {p : Port}
    (meta : p = .written ∨ p = .offset) {b : Nat} (hb : b < 8) (v : UInt8) :
    ByteSafe sizes issued a p b v :=
  byteSafe ok (by rcases meta with rfl | rfl <;> exact hb) v

/-- No written output byte aliases an input byte or either metadata word.
The same statement covers overlap between the two metadata words. -/
theorem distinct_bytes {sizes issued a} (ok : check sizes issued a = true)
    {p q : Port} (distinct : p ≠ q) {s t : Span} (ps : a.span p = some s) (qt : a.span q = some t)
    {i j : Nat} (hi : i < a.bytes p) (hj : j < a.bytes q) : s.addr i ≠ t.addr j := by
  have sep := ((of_decide_eq_true ok) p (mem_ports p)).2 q (mem_ports q) distinct
  exact Span.disjoint_addr_ne (by simpa [separate, ps, qt] using sep)
    (by rwa [span_length ps]) (by rwa [span_length qt])

section Examples

private def one : List Loan := [⟨⟨0, 0, 24⟩, .write⟩]
private def emptyIO : Args := ⟨none, none, (0, 8), (0, 16), 0, 0⟩

example : check #[24] one emptyIO = true := by decide
example : check #[24] one {emptyIO with cap := 1} = false := by decide
-- One 8-byte index occupies bytes 0..7. An input starting at byte 7 overlaps.
example : check #[24] one ⟨some (0, 7), some (0, 0), (0, 8), (0, 16), 1, 1⟩ = false := by decide
example : check #[24] [⟨⟨0, 0, 24⟩, .read⟩] emptyIO = false := by decide

end Examples
end Colang.IndexGrants
