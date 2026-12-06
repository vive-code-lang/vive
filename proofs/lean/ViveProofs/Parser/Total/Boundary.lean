-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total.Bodies
import ViveProofs.Text.Prefix

/-! A reader at the final marker emits a diagnostic. In a scope
    without a place named by the marker, the identifier branch stops
    before any recursive call. -/
namespace ViveProofs.Parser.Total
open Vive.Surface
open scoped Pass.Recursion

def Rejects (p : Parse α) (s : Cursor) := ∃ msg t, p s = .error msg t ∧ Outcome s (EStateM.Result.error msg t : EStateM.Result String Cursor α)

theorem Rejects.preserves (r : Rejects p s) : Preserves p s := by
  obtain ⟨_,_,eq,span⟩ := r
  unfold Preserves
  rw [eq]
  exact span

private theorem reject (good : Preserves p s) (no : ∀ x t, ¬Reads p s x t) : Rejects p s := by
  cases hit : p s with
  | ok x t => exact (no _ _ hit).elim
  | error e t => exact ⟨_,_,hit,by simpa [Preserves,hit] using good⟩

private theorem Rejects.bind {p : Parse α} (h : Rejects p s) (q : α → Parse β) : Rejects (p >>= q) s := by
  obtain ⟨msg,t,eq,ok⟩ := h
  exact ⟨msg,t,by simp [Bind.bind,EStateM.bind,eq],ok⟩

private theorem atStart {p : Parse α} {f : α → Parse β} (h : p s = .ok x s) :
    Rejects (p >>= f) s ↔ Rejects (f x) s := by
  simp [Rejects,Bind.bind,EStateM.bind,h]

structure Boundary (s : Cursor) : Prop where
  marker : (token s).text = "<eof>"
  notName : ¬Named s "<eof>"

theorem marker_invalid : validName "<eof>" = false := by decide +kernel

private theorem unquoted : "<eof>".startsWith "\"" = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨rest,eq⟩ := (Text.startsWith_iff _ _).mp h
  change ['<','e','o','f','>'] = '"' :: rest at eq
  cases eq

private theorem nonnumeric : "<eof>".front.isDigit = false := by decide +kernel

theorem Boundary.name (b : Boundary s) : Rejects identifier s := by
  apply reject After.identifier.start
  intro x t read
  obtain ⟨rfl,hit,_⟩ := reads_identifier.mp read
  rw [b.marker] at hit
  exact b.notName hit

theorem Boundary.primary (b : Boundary s) (flag) : Rejects (Vive.Surface.Parser.primary (token s) flag "<eof>") s := by
  rw [Vive.Surface.Parser.primary] <;> try decide
  simp only [Token.isDecimal,Token.isBase10,b.marker,nonnumeric,unquoted,Bool.false_and,Bool.and_false,Bool.false_eq_true,
    ↓reduceIte,pure_bind,bind_assoc]
  apply b.name.bind

theorem Boundary.value (b : Boundary s) (m) : Rejects (expression m) s := by
  have ordinary : s.hasPlace "<eof>" = false := Bool.eq_false_iff.mpr fun h => b.notName (.inr h)
  have head : ["edit","move","&"].contains "<eof>" = false := by decide
  have getEq : (get : Parse Cursor) s = .ok s s := rfl
  rw [expression,atStart (peek_eq _),atStart getEq,atStart (peekAt_eq _)]
  simp only [b.marker,ordinary,Bool.false_eq_true,↓reduceIte,head,Bool.and_false,Bool.false_and,pure_bind]
  exact (b.primary s.logicalFrame).bind _

private theorem Boundary.command (b : Boundary s) : Rejects (statementFrom (token s)) s := by
  rw [statementFrom.eq_def,b.marker]
  simp only
  by_cases reserved_ : reserved "<eof>" = true
  · simp only [reserved_,Bool.true_or,↓reduceIte]
    exact ⟨_,_,rfl,(After.error _ "S_UNSUPPORTED" _ (by simp [Code])).start⟩
  · have brace : ("<eof>" == "{") = false := by decide
    simp only [reserved_,brace,Bool.or_false,Bool.false_eq_true,↓reduceIte,pure_bind]
    exact b.name.bind _

theorem Boundary.stmt (b : Boundary s) : Rejects statement s := by
  rw [statement,atStart (peek_eq _)]
  exact b.command.bind _

theorem Boundary.body (b : Boundary s) : Rejects block s := by
  have start : Rejects (expect "{") s := by
    apply reject (After.expect _).start
    intro x t h
    have head := (reads_expect.mp h).1
    simp [b.marker] at head
  rw [block]
  unfold Vive.Surface.Parser.braces
  rw [atStart (peek_eq _)]
  exact start.bind _

end ViveProofs.Parser.Total
