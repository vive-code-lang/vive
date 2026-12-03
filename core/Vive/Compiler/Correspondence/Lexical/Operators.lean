-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Checks

/-! Compute a symbolic result for an authored mathematical operator
    under facts from the actual control path. Its value is valid for
    every assignment satisfying those facts. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR

abbrev Symbolic (f : Facts) (answer : Inputs → Option UInt64) :=
  {out : Option Term // Fact f fun v => answer v = out.map (Term.eval v)}

private def guard {P : Inputs → Prop} [∀ v, Decidable (P v)] {value : Inputs → Option UInt64}
    (known : Option (Decision f P)) (w : Term) (rule : ∀ v, value v = if P v then some (w.eval v) else none) :
    Option (Symbolic f value) := do
  let ⟨b,h⟩ ← known
  match b with
  | true => return ⟨some w,fun v hv => by simp [rule v,h v hv]⟩
  | false => return ⟨none,fun v hv => by simp [rule v,h v hv]⟩

def restrict? (f : Facts) (d : Domain) (x : Term) :
    Option (Symbolic f fun v => if d.contains (x.eval v) then some (x.eval v) else none) :=
  guard (within? f x d) x (fun _ => rfl)

private theorem arith_iff (k : Arithmetic) (x y : UInt64) :
    Word.arithmetic k false x y = if k.fits x y then some (k.op.eval x y) else none := by
  by_cases pass : k.fits x y = true
  · simp [Word.arithmetic,pass,←Arithmetic.exact_result pass]
  · simp [Word.arithmetic,pass]

private def arithmetic? (f : Facts) (k : Arithmetic) (wrap : Bool) (x y : Term) :
    Option (Symbolic f fun v => Word.arithmetic k wrap (x.eval v) (y.eval v)) :=
  match wrap with
  | false => guard (fits? f k x y) (.binary k.op x y) (fun _ => by simp [arith_iff])
  | true => some ⟨some (.binary k.op x y),fun _ _ => by simp [Word.arithmetic,←Arithmetic.wraps]⟩

private def division? (f : Facts) (rem : Bool) (x y : Term) :
    Option (Symbolic f fun v => Word.applyWord (if rem then "%" else "/") false (x.eval v) (y.eval v)) := do
  let ⟨b,h⟩ ← zero? f y
  match b with
  | true => return ⟨none,fun v hv => by cases rem <;> simp [Word.applyWord,h v hv]⟩
  | false =>
    return ⟨some (.divide rem x y),fun v hv => by
      cases rem <;> simp [Word.applyWord,h v hv,div,←UInt64.toNat_div,←UInt64.toNat_mod]⟩

private def shift (left wrap : Bool) := if left then Word.shiftLeft wrap else Word.shiftRight wrap
private def bin (left : Bool) := if left then Bin.shl else Bin.shr

private theorem wraps (left : Bool) (x y : UInt64) :
    shift left true x y = some ((bin left).eval x y) := by
  cases left
  · simp [shift,bin,Word.shiftRight,←(Arithmetic.shifts x y).1]
  · simp only [shift,bin,Word.shiftLeft,↓reduceIte,Option.some.injEq]
    apply UInt64.toNat_inj.mp
    simp [(Arithmetic.shifts x y).2]

private theorem checked (left : Bool) (x y : UInt64) :
    shift left false x y = if validShift left x y then some ((bin left).eval x y) else none := by
  by_cases ok : validShift left x y
  · rw [if_pos ok, ←wraps]
    have count : y.toNat < 64 := ok.1
    cases left <;> simp_all [shift,Word.shiftLeft,Word.shiftRight,validShift,Nat.mod_eq_of_lt count]
  · rw [if_neg ok]
    cases left <;> simp_all [shift,Word.shiftLeft,Word.shiftRight,validShift]

private def shiftVal? (f : Facts) (left wrap : Bool) (x y : Term) :
    Option (Symbolic f fun v => shift left wrap (x.eval v) (y.eval v)) :=
  match wrap with
  | true => some ⟨some (.binary (bin left) x y),fun _ _ => by simp [wraps]⟩
  | false => guard (shift? f left x y) (.binary (bin left) x y) (fun _ => by simp [checked])

def operator? (f : Facts) (op : String) (x y : Term) :
    Option (Symbolic f fun v => Word.applyWord op false (x.eval v) (y.eval v)) :=
  match op with
  | "+" => arithmetic? f .add false x y
  | "+%" => arithmetic? f .add true x y
  | "-" => arithmetic? f .sub false x y
  | "-%" => arithmetic? f .sub true x y
  | "*" => arithmetic? f .mul false x y
  | "*%" => arithmetic? f .mul true x y
  | "/" => division? f false x y
  | "%" => division? f true x y
  | "<<" => shiftVal? f true false x y
  | "<<%" => shiftVal? f true true x y
  | ">>" => shiftVal? f false false x y
  | ">>%" => shiftVal? f false true x y
  | "&" => some ⟨some (.binary .band x y),fun _ _ => by simp [Word.applyWord,Bin.eval]⟩
  | "|" => some ⟨some (.binary .bor x y),fun _ _ => by simp [Word.applyWord,Bin.eval]⟩
  | "^" => some ⟨some (.binary .xor x y),fun _ _ => by simp [Word.applyWord,Bin.eval]⟩
  | _ => none

end Vive.Compiler.Correspondence.Lexical
