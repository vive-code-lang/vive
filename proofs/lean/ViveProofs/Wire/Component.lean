-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import ViveProofs.Text.Escape

/-! Native symbol components combine a decimal length with an escaped
    sequence of Unicode scalar values. Each stage is prefix-decodable. -/
namespace ViveProofs.Wire.Component
open Vive.Identifier

private def digit (c : Char) := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

private theorem spelling (d : Nat) (m : d < 16) : digit d.digitChar = d ∧ d.digitChar.isAlphanum := by
  have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def step (base n : Nat) (c : Char) := n * base + digit c

private theorem decode (fuel n : Nat) (acc : List Char) (bound : n < fuel) (base : b = 10 ∨ b = 16) :
    (Nat.toDigitsCore b fuel n acc).foldl (step b) 0 = acc.foldl (step b) n := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ fuel ih =>
    have low : n % b < 16 := by rcases base with rfl|rfl <;> omega
    have digit_ := (spelling _ low).1
    have sum : n / b * b + n % b = n := by rcases base with rfl|rfl <;> omega
    rw [Nat.toDigitsCore]
    split
    · rename_i zero
      have start : n / b = 0 := zero
      rw [start] at sum
      rw [List.foldl_cons,step,digit_,sum]
    · rename_i more
      have lt : n / b < fuel := by rcases base with rfl|rfl <;> omega
      rw [ih _ _ lt,List.foldl_cons,step,digit_,sum]

private def Alpha (cs : List Char) := ∀ c ∈ cs, c.isAlphanum = true

private theorem clean (fuel n : Nat) (acc : List Char) (h : Alpha acc) (base : b = 10 ∨ b = 16) :
    Alpha (Nat.toDigitsCore b fuel n acc) := by
  induction fuel generalizing n acc with
  | zero => exact h
  | succ fuel ih =>
    have bound : n % b < 16 := by rcases base with rfl|rfl <;> omega
    have next : Alpha (Nat.digitChar (n % b) :: acc) := List.forall_mem_cons.mpr ⟨(spelling _ bound).2,h⟩
    rw [Nat.toDigitsCore]
    split
    · exact next
    · exact ih _ _ next

private theorem digits (base : b = 10 ∨ b = 16) (n : Nat) : Alpha (Nat.toDigits b n) := clean _ _ _ (by simp [Alpha]) base

theorem delimiter (base : b = 10 ∨ b = 16) (n : Nat) : '_' ∉ Nat.toDigits b n :=
  fun h => Bool.noConfusion (digits base n '_' h)

theorem digits_unique (base : b = 10 ∨ b = 16) (same : Nat.toDigits b n = Nat.toDigits b m) : n = m := by
  have read (a : Nat) : (Nat.toDigits b a).foldl (step b) 0 = a := decode _ _ _ (by omega) base
  rw [←read n,←read m,same]

private theorem terminated {xs ys as bs : List Char} (lx : '_' ∉ xs) (ly : '_' ∉ ys)
    (eq : xs ++ '_' :: as = ys ++ '_' :: bs) : xs = ys ∧ as = bs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,(List.cons.inj eq).2⟩
    | cons y ys => exact (ly (List.mem_cons.mpr (.inl (List.cons.inj eq).1))).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (lx (List.mem_cons.mpr (.inl (List.cons.inj eq).1.symm))).elim
    | cons y ys =>
      obtain ⟨rfl,rest⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := ih (fun m => lx (List.mem_cons_of_mem _ m)) (fun m => ly (List.mem_cons_of_mem _ m)) rest
      exact ⟨rfl,rfl⟩

private theorem literal (ok : Char.isAlphanum c) : c ≠ '_' := by rintro rfl; contradiction

def part (c : Char) := if Char.isAlphanum c then [c] else '_' :: Nat.toDigits 16 c.toNat ++ ['_']

theorem piece (same : part x ++ xs = part y ++ ys) : x = y ∧ xs = ys := by
  unfold part at same
  cases a : Char.isAlphanum x <;> cases b : Char.isAlphanum y <;> simp only [a,b,Bool.false_eq_true,↓reduceIte,List.cons_append,
    List.nil_append,List.append_assoc,List.cons.injEq] at same
  · obtain ⟨tag,rest⟩ := terminated (delimiter (.inr rfl) x.toNat) (delimiter (.inr rfl) y.toNat) same.2
    exact ⟨by simpa using congrArg Char.ofNat (digits_unique (.inr rfl) tag),rest⟩
  · exact (literal b same.1.symm).elim
  · exact (literal a same.1).elim
  · exact same

def payload (cs : List Char) := cs.flatMap part

theorem payload_unique (eq : payload xs = payload ys) : xs = ys := by
  have has (x) : part x ≠ [] := by unfold part; split <;> simp
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (has y (List.append_eq_nil_iff.mp eq.symm).1).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (has x (List.append_eq_nil_iff.mp eq).1).elim
    | cons y ys =>
      have parts : part x ++ payload xs = part y ++ payload ys := by simpa [payload] using eq
      obtain ⟨rfl,same⟩ := piece parts
      rw [ih same]

private theorem shape (out : String) (c : Char) :
    (appendComponent.append out c).data = out.data ++ part c := by
  unfold part appendComponent.append
  split <;> rfl

private theorem appended (out s : String) :
    (appendComponent out s).toList =
      out.toList ++ Nat.toDigits 10 (payload s.toList).length ++ '_' :: payload s.toList := by
  let raw := Vive.Text.appendEscaped Char.isAlphanum appendComponent.append "" s
  have body : raw.toList = payload s.toList :=
    Text.escaped shape (fun c h => by simp [part,h]) "" s
  change (((Vive.Text.appendPlain out (toString raw.length)).push '_') ++ raw).toList = _
  rw [Text.appendPlain]
  change ((out.toList ++ Nat.toDigits 10 raw.toList.length) ++ ['_']) ++ raw.toList = _
  rw [body,List.append_assoc]; rfl

theorem encoded (s : String) :
    (component s).toList = Nat.toDigits 10 (payload s.toList).length ++ '_' :: payload s.toList :=
  appended "" s

def NameChar (c : Char) := c.isAlphanum ∨ c = '_'

private theorem escaped (mem : c ∈ part x) : NameChar c := by
  unfold part at mem
  split at mem
  · rename_i valid
    rw [List.mem_singleton.mp mem]
    exact .inl valid
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at mem
  rcases mem with (rfl|m)|rfl
  · exact .inr rfl
  · exact .inl (digits (.inr rfl) _ _ m)
  · exact .inr rfl

/-- Every scalar of the completed component belongs to the C identifier alphabet. -/
theorem alphabet (mem : c ∈ (component s).toList) : NameChar c := by
  rw [encoded,List.mem_append,List.mem_cons] at mem
  rcases mem with len|rfl|body
  · exact .inl (digits (.inl rfl) _ _ len)
  · exact .inr rfl
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp body
  exact escaped m

/-- A decimal count locates a field boundary even when its payload contains the delimiter. -/
theorem counted {xs ys as bs : List Char}
    (eq : Nat.toDigits 10 xs.length ++ '_' :: (xs ++ as) = Nat.toDigits 10 ys.length ++ '_' :: (ys ++ bs)) :
    xs = ys ∧ as = bs := by
  obtain ⟨len,wire⟩ := terminated (delimiter (.inl rfl) _) (delimiter (.inl rfl) _) eq
  exact List.append_inj wire (digits_unique (.inl rfl) len)

theorem boundary {s t : String} (eq : (component s).toList ++ xs = (component t).toList ++ ys) : s = t ∧ xs = ys := by
  simp only [encoded,List.append_assoc,List.cons_append] at eq
  have split := counted eq
  exact ⟨congrArg String.mk (payload_unique split.1),split.2⟩

theorem nonempty (s : String) : (component s).toList ≠ [] := by rw [encoded]; simp

theorem parts (xs ys : List String) (eq : xs.flatMap (fun x => (component x).toList) = ys.flatMap (fun y => (component y).toList)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (nonempty y (List.append_eq_nil_iff.mp eq.symm).1).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (nonempty x (List.append_eq_nil_iff.mp eq).1).elim
    | cons y ys =>
      simp only [List.flatMap_cons] at eq
      obtain ⟨rfl,rest⟩ := boundary eq
      rw [ih ys rest]

private theorem join (xs : List String) (out : String) :
    (xs.foldl appendComponent out).toList = out.toList ++ xs.flatMap (fun s => (component s).toList) := by
  induction xs generalizing out with
  | nil => simp
  | cons s xs ih => simp only [List.foldl_cons,ih,appended,List.flatMap_cons,encoded,List.append_assoc]

theorem joined_alphabet {xs : List String} (mem : c ∈ (Vive.Identifier.sequence xs).toList) : NameChar c := by
  rw [Vive.Identifier.sequence,join] at mem
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp mem
  exact alphabet hit

theorem prefixed {xs ys : List String} (out : String) :
    xs.foldl appendComponent out = ys.foldl appendComponent out ↔ xs = ys := by
  refine ⟨fun eq => parts _ _ ?_,fun eq => by rw [eq]⟩
  have same := congrArg String.toList eq
  rw [join,join] at same
  exact List.append_cancel_left same

theorem sequence {xs ys : List String} : Vive.Identifier.sequence xs = Vive.Identifier.sequence ys ↔ xs = ys :=
  prefixed ""

theorem injective : component a = component b ↔ a = b := by
  refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
  exact (boundary (xs := []) (ys := []) (by rw [eq])).1

end ViveProofs.Wire.Component
