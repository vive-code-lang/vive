-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Word
import Vive.Core.Reference.Library.Bytes.Order.Model

/-! Probe a single byte or an entire big-endian word. The right edge of
    an equal probe advances the known common prefix. A probe beginning
    anywhere within that prefix may overlap earlier equal bytes. -/
namespace Vive.Core.Reference.Library.Bytes.Order

inductive Width where | byte | word
def Width.layout : Width → ByteLayout | .byte => .u8 | .word => .u64be
def Width.size (w : Width) := w.layout.bytes

private def scan (a b : Nat → UInt8) (i : Nat) : Nat → Bool
  | 0 => false
  | n+1 => decide (a i < b i) || (decide (a i = b i) && scan a b (i+1) n)

private theorem less (a b : ByteView) (m : Memory) (i : Nat) (w : Width) :
    decide (a.wordAt m i w.layout < b.wordAt m i w.layout) = scan (byte m a) (byte m b) i w.size := by
  cases w with
  | byte =>
    simp [Width.layout,Width.size,ByteLayout.bytes,load_byte,scan,UInt64.lt_iff_toNat_lt,UInt8.lt_iff_toNat_lt]
  | word =>
    rw [show Width.word.layout = .u64be from rfl,Vive.ByteOrder.read_order]
    simp only [Width.layout,Width.size,ByteLayout.bytes,Vive.ByteOrder.firstLess,List.foldr,scan,byte,Nat.add_assoc]
    rfl

private theorem before (same : ∀ j < k, a j = b j) (bound : i+n ≤ k) : scan a b i n = false := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [scan,same i (by omega),ih (i := i+1) (by omega)]

private theorem differs (same : ∀ j < k, a j = b j) (hit : a k < b k)
    (start : i ≤ k) (stop : k < i+n) : scan a b i n = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases eq : i = k
    · subst i; simp [scan,hit]
    · simp [scan,same i (by omega),ih (i := i+1) (by omega) (by omega)]

def choice (x y : UInt64) : UInt64 := if x < y then 0 else 2

theorem Pair.chunk (p : Pair) (w : Width) (known : i ≤ p.first) (inside : i+w.size ≤ p.common) :
    let x := p.left.wordAt p.memory i w.layout
    let y := p.right.wordAt p.memory i w.layout
    (x = y ∧ i+w.size ≤ p.first) ∨ (x ≠ y ∧ choice x y = p.prefixOrder) := by
  let x := p.left.wordAt p.memory i w.layout
  let y := p.right.wordAt p.memory i w.layout
  have forward : decide (x < y) = scan p.a p.b i w.size := less ..
  have backward : decide (y < x) = scan p.b p.a i w.size := less ..
  have prior : ∀ j < p.first, p.a j = p.b j := fun _ h => p.before h
  have rev : ∀ j < p.first, p.b j = p.a j := fun _ h => (p.before h).symm
  change (x = y ∧ _) ∨ (x ≠ y ∧ choice x y = _)
  by_cases bound : i+w.size ≤ p.first
  · have fst := forward.trans (Order.before prior bound)
    have snd := backward.trans (Order.before rev bound)
    simp only [decide_eq_false_iff_not,UInt64.lt_iff_toNat_lt] at fst snd
    exact .inl ⟨UInt64.toNat_inj.mp (by omega), bound⟩
  · have stop : p.first < i + w.size := by omega
    have h := p.differs (show p.first < p.common by omega)
    have ne : p.first ≠ p.common := by omega
    by_cases ok : p.a p.first < p.b p.first
    · have lt : x < y := of_decide_eq_true (forward.trans (Order.differs prior ok known stop))
      exact .inr ⟨by intro eq; rw [eq] at lt; simp at lt,by simp [choice,lt,prefixOrder,ne,ok]⟩
    · have ok' : p.b p.first < p.a p.first := by
        have d : (p.a p.first).toNat ≠ (p.b p.first).toNat := fun eq => h (UInt8.toNat_inj.mp eq)
        rw [UInt8.lt_iff_toNat_lt] at ok ⊢
        omega
      have lt : y < x := of_decide_eq_true (backward.trans (Order.differs rev ok' known stop))
      have ge : ¬x < y := by rw [UInt64.lt_iff_toNat_lt] at lt ⊢; omega
      exact .inr ⟨by intro eq; rw [eq] at lt; simp at lt,by simp [choice,ge,prefixOrder,ne,ok]⟩

end Vive.Core.Reference.Library.Bytes.Order
