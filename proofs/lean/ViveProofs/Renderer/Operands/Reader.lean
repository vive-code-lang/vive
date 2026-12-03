-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Syntax
import ViveProofs.Text.Suffix

/-! Local equations of the scalar C expression reader used
    when composing generated operands and guard expressions. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Vive.C.Scalar (CType Expr Place)
open Vive.C.Scalar.Parser

def Standalone (tail : Tokens) := tail.head? ≠ some (.symbol "(") ∧ tail.head? ≠ some (.symbol "[")
def Closed (tail : Tokens) := tail.head? ≠ some (.symbol ".") ∧ tail.head? ≠ some (.symbol "->")

def Stop (prec : Nat) : Tokens → Bool
  | .symbol op :: _ => !(op == "?" && prec ≤ 1) && !(infix? op).any (prec ≤ ·.1)
  | _ => true

def NoCast (ts : Tokens) := ∀ name, ts.head? = some (.name name) → CType.parse? name = none

theorem NoCast.append (good : NoCast ts) (ne : ts ≠ []) : NoCast (ts ++ tail) := by
  cases ts <;> first | contradiction | exact good

theorem no_cast (ok : Valid name_) : NoCast [.name name_] := by
  intro n hit
  cases Token.name.inj (Option.some.inj hit)
  exact (identifier_iff.mp ok.ok).1

theorem fields_end (stop : Closed tail) : fields x tail = some (x,tail) := by
  unfold fields
  split
  · exact (stop.1 rfl).elim
  · exact (stop.2 rfl).elim
  · rfl

theorem suffixed (ok : Stop p tail) : suffix (n+1) {} p x tail = some (x,tail) := by
  cases tail with
  | nil => rfl
  | cons t ts =>
    cases t with
    | name | number | unsigned => rfl
    | symbol op =>
      change (!(op == "?" && p ≤ 1) && !(infix? op).any (p ≤ ·.1)) = true at ok
      obtain ⟨notCond,last⟩ := Bool.and_eq_true_iff.mp ok
      have no : ¬ (op == "?" && p ≤ 1) := by intro eq; rw [eq] at notCond; contradiction
      rw [suffix,if_neg no]
      cases got : infix? op with
      | none => rfl
      | some rule =>
        obtain ⟨prio,f⟩ := rule
        have low : prio < p := by simpa [got] using last
        simp [low]

theorem read_head (r : head n {} ts = some (x,rest)) : Vive.C.Scalar.Parser.read (n+1) {} p ts = suffix n {} p x rest := by
  rw [Vive.C.Scalar.Parser.read,r]
  rfl

private theorem simple (valid : Valid name_) :
    primary {} (.name name_ :: ts) = fields (.load (.outer (.name name_))) ts := by
  have bad := (identifier_iff.mp valid.ok).2.1
  rw [primary]
  · simp [valid.ok,guard,Vive.C.Scalar.Parser.lookup]
  all_goals intros; subst name_; exact bad (by decide)

private theorem bare (after : Standalone ts) :
    head (n+1) {} (.name name_ :: ts) = primary {} (.name name_ :: ts) := by
  have par : ∀ rest, ts ≠ .symbol "(" :: rest := fun _ eq => after.1 (by rw [eq]; rfl)
  have idx : ∀ rest, ts ≠ .symbol "[" :: rest := fun _ eq => after.2 (by rw [eq]; rfl)
  rw [head] <;> simp [par,idx]

theorem name_head (valid : Valid name_) (after : Standalone ts) :
    head (n+1) {} (.name name_ :: ts) = fields (.load (.outer (.name name_))) ts :=
  (bare after).trans (simple valid)

theorem member (valid : Valid name_) :
    fields (.load (.outer p)) (.symbol "." :: .name name_ :: rest) =
      fields (.load (.outer (.field p name_))) rest := by
  simp [fields,valid.ok,guard]

theorem paren (notType : NoCast ts)
    (inner : Vive.C.Scalar.Parser.read n {} 1 ts = some (x,.symbol ")" :: rest)) :
    head (n+1) {} (.symbol "(" :: ts) = fields x rest := by
  by_cases form : ∃ name rest, ts = .name name :: .symbol ")" :: rest
  · obtain ⟨name,_,rfl⟩ := form
    rw [head,notType name rfl,inner]
    rfl
  rw [head,inner]
  · rfl
  · exact fun _ _ eq => form ⟨_,_,eq⟩

theorem star (inner : head n {} ts = some (.load (.outer p),rest)) :
    head (n+1) {} (.symbol "*" :: ts) = some (.load (.outer (.deref p)),rest) := by
  rw [head,inner]
  rfl

theorem cast (ty_ : CType.parse? spelling = some ty) (inner : head n {} ts = some (x,rest)) :
    head (n+1) {} (.symbol "(" :: .name spelling :: .symbol ")" :: ts) = some (.cast ty x,rest) := by
  rw [head,ty_,inner]
  rfl

theorem constant_head (i n : Nat) (ts : Tokens) :
    head (n+1) {} (.name "UINT64_C" :: .symbol "(" :: .number i :: .symbol ")" :: ts) =
      fields (.literal .u64 i) ts := by
  have suffix (s p : String) : s.endsWith p ↔ List.IsSuffix p.toList s.toList := by
    rw [Text.endsWith_iff]
    exact exists_congr fun _ => eq_comm
  have h : Vive.C.Scalar.SignedShift.width? "UINT64_C" = none := by
    simp only [Vive.C.Scalar.SignedShift.width?,suffix]
    decide
  rw [head,h]
  · change (fields (.literal .u64 i) ts >>= pure) = _
    exact bind_pure _
  all_goals simp

theorem maximum (after : Standalone ts) : head (n+1) {} (.name "UINT8_MAX" :: ts) =
    some (.literal .int 255,ts) := by
  rw [bare after,primary]

theorem negate (inner : head n {} ts = some (x,rest)) :
    head (n+1) {} (.symbol "!" :: ts) = some (.unary .logicalNot x,rest) := by
  rw [head,inner] <;> first | rfl | decide

theorem infixed (rule : infix? op = some (power,f)) (notCond : op ≠ "?") (available : p ≤ power)
    (next : Vive.C.Scalar.Parser.read n {} (power+1) ts = some (y,rest)) :
    suffix (n+1) {} p x (.symbol op :: ts) = suffix n {} p (f x y) rest := by
  rw [suffix]
  simp [notCond,rule,Nat.not_lt.mpr available,next]

end ViveProofs.Renderer.Operands
