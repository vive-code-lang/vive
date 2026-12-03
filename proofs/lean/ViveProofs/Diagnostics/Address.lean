-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Origins
import Vive.Surface.Syntax

/-! VC-018. Diagnostic coordinates cross module boundaries as strings.
   Prove recovery of the primary address and the entire reason, including
   embedded separators, for the three formats emitted by the compiler. -/
namespace ViveProofs.Diagnostics.Address
open Vive.Surface.Frame LocatedMessage

private theorem decimal (d : Nat) (bound : d < 10) :
    d.digitChar.isDigit = true ∧ d.digitChar.toNat - '0'.toNat = d := by
  have h : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem consume (n d : Nat) (tail : List Char) (bound : d < 10) :
    digits n (d.digitChar :: tail) = digits (10*n+d) tail := by
  have neq : d.digitChar ≠ ':' := by
    have h := (decimal d bound).1
    intro bad
    rw [bad] at h
    contradiction
  simp only [digits,neq,(decimal d bound).1,(decimal d bound).2,ite_true]

private theorem fromDigits (fuel n : Nat) (tail : List Char) (enough : n < fuel) :
    ((Nat.toDigitsCore 10 fuel n tail).head?.any Char.isDigit) = true ∧
      digits 0 (Nat.toDigitsCore 10 fuel n tail) = digits n tail := by
  induction fuel generalizing n tail with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.toDigitsCore]
    split
    · have rem : n % 10 = n := by omega
      have bound : n < 10 := by omega
      simp [rem,consume,decimal,bound]
    · have bound : n % 10 < 10 := by omega
      obtain ⟨nonempty,ok⟩ := ih (n/10) ((n%10).digitChar :: tail) (by omega)
      rw [consume _ _ _ bound, show 10*(n/10)+n%10 = n by omega] at ok
      exact ⟨nonempty,ok⟩

private theorem digitsAppend (fuel n : Nat) (xs ys : List Char) :
    Nat.toDigitsCore 10 fuel n xs ++ ys = Nat.toDigitsCore 10 fuel n (xs ++ ys) := by
  induction fuel generalizing n xs with
  | zero => rfl
  | succ fuel ih =>
    simp only [Nat.toDigitsCore]
    split <;> simp [ih]

@[simp] theorem number_field (n : Nat) (tail : List Char) :
    number ((toString n).data ++ ':' :: tail) = some (n,tail) := by
  change number (Nat.toDigitsCore 10 (n+1) n [] ++ ':' :: tail) = _
  rw [digitsAppend]
  obtain ⟨start,value⟩ := fromDigits (n+1) n (':' :: tail) (by omega)
  simp [number,start,value,digits,guard]

@[simp] private theorem field (n : Nat) (tail : List Char) :
    ((toString n).data ++ tail).head?.any Char.isDigit = true := by
  change (Nat.toDigitsCore 10 (n+1) n [] ++ tail).head?.any Char.isDigit = true
  rw [digitsAppend]
  exact (fromDigits (n+1) n tail (by omega)).1

private theorem nonspace (n : Nat) (tail chars : List Char) :
    (toString n).data ++ tail ≠ ' ' :: chars := by
  intro h
  have start := field n tail
  rw [h] at start
  contradiction

@[simp] private theorem toString_string (s : String) : toString s = s := rfl

@[simp] private theorem text (s : String) : s.data.asString = s := rfl

private theorem string_append (a b : String) : (a ++ b).toList = a.toList ++ b.toList := rfl

/-- Both the path and reason can contain arbitrary Unicode text, colons
    and spaces. The issuing parser knows the file it was reading. -/
theorem read_render (file : Option String) (line : Nat) (address : Address) (reason : String) :
    read file (render file line address reason) = some (line,address,reason) := by
  cases address with
  | row =>
    unfold LocatedMessage.read render
    simp [string_append,coordinates,nonspace]
  | token col =>
    unfold LocatedMessage.read render
    simp [string_append,coordinates,nonspace]
  | declaration =>
    cases file <;> unfold LocatedMessage.read render <;> simp [string_append,declaration]

theorem locate_render (origin : site? line = some src) :
    locate site? file (render file line address reason) =
      render (src.file <|> file) src.number (address.locate src) reason := by
  simp [locate,read_render,origin]

private theorem failAt_format {α : Type} (file : Option String) (site : Vive.Surface.Site) (code why : String) :
    Vive.Surface.failAt (α := α) (file.getD "<source>") site code why =
      .error (render file site.line (.token site.column) s!"{code}: {why}") := by
  unfold Vive.Surface.failAt render
  congr 1
  apply String.ext
  simp [string_append]

/-- The real parser's error retains its category and complete reason
    at the remapped address, including generated tokens in imports. -/
theorem surface {α : Type} (e : Expansion) (file : Option String) (at_ : Vive.Surface.Site)
    (site : e.site? at_.line = some src) (code why : String) :
    (Vive.Surface.failAt (α := α) (file.getD "<source>") at_ code why).mapError (e.locateError file) =
      Vive.Surface.failAt ((src.file <|> file).getD "<source>")
        {at_ with line := src.number, column := src.column at_.column} code why := by
  simp [failAt_format,Expansion.locateError,Except.mapError,locate_render site,Address.locate]

private theorem problem_format {α : Type} (line : Vive.Source.Line) (reason : String) :
    line.problem (α := α) reason = .error (render line.file line.number .declaration reason) := by
  unfold Vive.Source.Line.problem Vive.Source.Line.location render
  congr 1
  apply String.ext
  simp [string_append]

/-- Issuing a Core declaration problem and then remapping it is
    equivalent to issuing the problem at the remapped line. -/
theorem core {α : Type} (e : Expansion) (line : Vive.Source.Line) (why : String) :
    (line.problem (α := α) why).mapError (e.locateError line.file) = (e.locate line).problem why := by
  simp only [problem_format,Expansion.locateError,Except.mapError,locate,read_render,Expansion.locate]
  cases e.site? line.number <;> rfl

end ViveProofs.Diagnostics.Address
