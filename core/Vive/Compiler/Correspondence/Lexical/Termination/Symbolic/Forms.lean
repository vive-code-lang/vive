-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Terms

/-! A symbolic packet records the known words of a prefix and whether
    further words are possible. Unknown values represent unconstrained
    call replies. Each known word is a term in the original inputs. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
def Word (v : Lexical.Inputs) (t : Option Term) (x : UInt64) := ∀ {e}, t = some e → e.eval v = x

theorem Word.any : Word v none x := by intro _ eq; cases eq
theorem Word.term (eq : e.eval v = x) : Word v (some e) x := by intro _ h; cases h; exact eq

inductive PacketForm where
  | any
  | nil
  | cons (head : Option Term) (tail : PacketForm)

namespace PacketForm
def atom (e : Option Term) := cons e nil

inductive Fits (v : Lexical.Inputs) : PacketForm → Packet → Prop where
  | any : Fits v any xs
  | nil : Fits v nil []
  | cons (a : Word v e x) (b : Fits v p xs) : Fits v (cons e p) (x::xs)

def append : PacketForm → PacketForm → PacketForm
  | any,_ => any
  | nil,b => b
  | cons t r,b => cons t (append r b)

theorem Fits.append (a : Fits v p xs) (b : Fits v q ys) : Fits v (p.append q) (xs++ys) := by
  induction a with
  | nil => exact b
  | any => exact .any
  | cons x _ ih => exact .cons x ih

def take : Nat → PacketForm → PacketForm
  | 0,_ => nil
  | n+1,cons t r => cons t (take n r)
  | _,xs => xs

def drop : Nat → PacketForm → PacketForm
  | 0,x => x
  | n+1,cons _ r => drop n r
  | _,xs => xs

theorem Fits.take (ok : Fits v p xs) (n : Nat) : Fits v (p.take n) (xs.take n) := by
  induction n generalizing xs p with
  | zero => exact .nil
  | succ n ih =>
    cases ok with
    | any => exact .any
    | nil => exact .nil
    | cons t r => exact .cons t (ih r)

theorem Fits.drop (ok : Fits v p xs) (n : Nat) : Fits v (p.drop n) (xs.drop n) := by
  induction n generalizing xs p with
  | zero => exact ok
  | succ n ih =>
    cases ok with
    | any => exact .any
    | nil => exact .nil
    | cons _ r => exact ih r

def cell : PacketForm → Nat → Option Term
  | cons t _,0 => t
  | cons _ r,n+1 => cell r n
  | _,_ => none

theorem Fits.value (ok : Fits v p xs) (known : p.cell i = some t) : xs[i]? = some (t.eval v) := by
  induction ok generalizing i with
  | nil | any => cases i <;> cases known
  | cons h _ ih =>
    cases i
    · simp only [List.getElem?_cons_zero]; exact congrArg some (h known).symm
    · exact ih known

def scalar : PacketForm → Option (Option Term)
  | any => some none
  | cons t any | cons t nil => some t
  | _ => none

theorem Fits.scalar (ok : Fits v p [x]) : ∃ t, p.scalar = some t ∧ Word v t x := by
  cases ok with
  | any => exact ⟨none,rfl,@Word.any _ _⟩
  | cons k tail => cases tail <;> exact ⟨_,rfl,@k⟩

end PacketForm

abbrev Environment := Binding → PacketForm

def Environment.add (env : Environment) (k : Binding) (p : PacketForm) : Environment :=
  fun n => if n = k then p else env n

def Fits (v : Lexical.Inputs) (env : Environment) (s : Scope) :=
  ∀ {k xs}, s.lookup k = some xs → PacketForm.Fits v (env k) xs

theorem Fits.add (env : Fits v e s) (known : PacketForm.Fits v p xs) :
    Fits v (e.add k p) ((k,xs)::s) := by
  intro n ys h
  by_cases eq : n = k
  · subst k; simp [List.lookup] at h; cases h; simpa [Environment.add] using known
  · simp only [Environment.add,eq,if_false]
    exact env (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using h)

theorem Fits.empty : Fits v (fun _ => .any) s := fun _ => .any

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
