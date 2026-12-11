-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Syntax
import ViveProofs.Text.Suffix

/-! Local equations of the scalar C expression reader used
    when composing generated operands and guard expressions. -/
namespace ViveProofs.Renderer.Operands
open Vive.C (Fuel)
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

variable {scope : Scope}

theorem suffixed (ok : Stop p tail) : suffix (.count (n+1)) scope p x tail = some (x,tail) := by
  cases tail with
  | nil => rfl
  | cons t ts =>
    cases t with
    | name | number | unsignedInt | unsigned => rfl
    | symbol op =>
      change (!(op == "?" && p ≤ 1) && !(infix? op).any (p ≤ ·.1)) = true at ok
      obtain ⟨notCond,last⟩ := Bool.and_eq_true_iff.mp ok
      have no : ¬ (op == "?" && p ≤ 1) := by intro eq; rw [eq] at notCond; contradiction
      rw [Fuel.count,suffix,if_neg no]
      cases got : infix? op with
      | none => rfl
      | some rule =>
        obtain ⟨prio,f⟩ := rule
        have low : prio < p := by simpa [got] using last
        simp [low]

theorem read_head (r : head (.count n) scope ts = some (x,rest)) : Vive.C.Scalar.Parser.read (.count (n+1)) scope p ts = suffix (.count n) scope p x rest := by
  rw [Fuel.count,Vive.C.Scalar.Parser.read,r]
  rfl

private theorem simple (valid : Valid name_) (free : scope.tables.lookup name_ = none)
    (scalar : scope.product ≠ some name_) :
    primary scope (.name name_ :: ts) = fields (.load (Vive.C.Scalar.Parser.lookup scope name_)) ts := by
  have bad := (identifier_iff.mp valid.ok).2.1
  rw [primary]
  · simp [valid.ok,guard,free,scalar]
  all_goals intros; subst name_; exact bad (by decide)

theorem bare (after : Standalone ts) :
    head (.count (n+1)) scope (.name name_ :: ts) = primary scope (.name name_ :: ts) := by
  have par : ∀ rest, ts ≠ .symbol "(" :: rest := fun _ eq => after.1 (by rw [eq]; rfl)
  have idx : ∀ rest, ts ≠ .symbol "[" :: rest := fun _ eq => after.2 (by rw [eq]; rfl)
  rw [Fuel.count,head] <;> simp [par,idx]

theorem scoped_name (valid : Valid name_) (after : Standalone ts) (free : scope.tables.lookup name_ = none)
    (scalar : scope.product ≠ some name_) :
    head (.count (n+1)) scope (.name name_ :: ts) = fields (.load (Vive.C.Scalar.Parser.lookup scope name_)) ts :=
  (bare after).trans (simple valid free scalar)

theorem name_head (valid : Valid name_) (after : Standalone ts) :
    head (.count (n+1)) {} (.name name_ :: ts) = fields (.load (.outer (.name name_))) ts :=
  scoped_name (scope := {}) valid after rfl (by simp)

theorem member (valid : Valid name_) :
    fields (.load (.outer p)) (.symbol "." :: .name name_ :: rest) =
      fields (.load (.outer (.field p name_))) rest := by
  simp [fields,valid.ok,guard]

theorem paren (notType : NoCast ts)
    (inner : Vive.C.Scalar.Parser.read (.count n) scope 1 ts = some (x,.symbol ")" :: rest)) :
    head (.count (n+1)) scope (.symbol "(" :: ts) = fields x rest := by
  by_cases form : ∃ name rest, ts = .name name :: .symbol ")" :: rest
  · obtain ⟨name,_,rfl⟩ := form
    rw [Fuel.count,head,notType name rfl,inner]
    rfl
  rw [Fuel.count,head,inner]
  · rfl
  · exact fun _ _ eq => form ⟨_,_,eq⟩

theorem star (inner : head (.count n) scope ts = some (.load (.outer p),rest)) :
    head (.count (n+1)) scope (.symbol "*" :: ts) = some (.load (.outer (.deref p)),rest) := by
  rw [Fuel.count,head,inner]
  rfl

theorem cast (ty_ : CType.parse? spelling = some ty) (inner : head (.count n) scope ts = some (x,rest)) :
    head (.count (n+1)) scope (.symbol "(" :: .name spelling :: .symbol ")" :: ts) = some (.cast ty x,rest) := by
  rw [Fuel.count,head,ty_,inner]
  rfl

private theorem constant_no_helper (name : String) (literal : name = "UINT32_C" ∨ name = "UINT64_C" ∨ name = "INT64_C") :
    Vive.C.Scalar.WordHelper.Kind.parse? name = none := by
  have suffix (s p : String) : s.endsWith p ↔ List.IsSuffix p.toList s.toList := by
    rw [Text.endsWith_iff]
    exact exists_congr fun _ => eq_comm
  have shift : Vive.C.Scalar.SignedShift.width? name = none := by
    simp only [Vive.C.Scalar.SignedShift.width?,suffix]
    rcases literal with rfl | rfl | rfl <;> decide
  have packed : Vive.C.Scalar.Packed.parse? name = none := by
    rcases literal with rfl | rfl | rfl <;> rfl
  unfold Vive.C.Scalar.WordHelper.Kind.parse?
  rw [shift,packed]
  rfl

theorem constant32_head (i n : Nat) (ts : Tokens) :
    head (.count (n+1)) scope (.name "UINT32_C" :: .symbol "(" :: .number i :: .symbol ")" :: ts) =
      fields (.literal .u32 i) ts := by
  rw [Fuel.count,head,readCall,constant_no_helper _ (Or.inl rfl)]
  · obtain ⟨names,tables,on⟩ := scope
    cases on <;> change (fields (.literal .u32 i) ts >>= pure) = _ <;> exact bind_pure _
  all_goals simp

theorem constant_head (i n : Nat) (ts : Tokens) :
    head (.count (n+1)) scope (.name "UINT64_C" :: .symbol "(" :: .number i :: .symbol ")" :: ts) =
      fields (.literal .u64 i) ts := by
  rw [Fuel.count,head,readCall,constant_no_helper _ (.inr (.inl rfl))]
  · obtain ⟨names,tables,on⟩ := scope
    cases on <;> change (fields (.literal .u64 i) ts >>= pure) = _ <;> exact bind_pure _
  all_goals simp

theorem maximum (after : Standalone ts) : head (.count (n+1)) scope (.name "UINT8_MAX" :: ts) =
    some (.literal .int 255,ts) := by
  rw [bare after,primary]

theorem negate (inner : head (.count n) scope ts = some (x,rest)) :
    head (.count (n+1)) scope (.symbol "!" :: ts) = some (.unary .logicalNot x,rest) := by
  rw [Fuel.count,head,inner] <;> first | rfl | decide

theorem infixed (rule : infix? op = some (power,f)) (notCond : op ≠ "?") (available : p ≤ power)
    (next : Vive.C.Scalar.Parser.read (.count n) scope (power+1) ts = some (y,rest)) :
    suffix (.count (n+1)) scope p x (.symbol op :: ts) = suffix (.count n) scope p (f x y) rest := by
  rw [Fuel.count,suffix]
  simp [notCond,rule,Nat.not_lt.mpr available,next]

theorem signed_head (i n : Nat) (ts : Tokens) :
    head (.count (n+1)) scope (.name "INT64_C" :: .symbol "(" :: .number i :: .symbol ")" :: ts) =
      fields (.literal .i64 i) ts := by
  rw [Fuel.count,head,readCall,constant_no_helper _ (.inr (.inr rfl))]
  · obtain ⟨names,tables,on⟩ := scope
    cases on <;> change (fields (.literal .i64 i) ts >>= pure) = _ <;> exact bind_pure _
  all_goals simp

theorem number_head (fits : i < 2^31) :
    head (.count (n+1)) scope (.number i :: ts) = fields (.literal .int i) ts := by
  change fields (.literal (if i < 2^31 then .int else .i64) _) ts = _
  rw [if_pos fits]

theorem negative (inner : head (.count n) scope ts = some (x,rest)) :
    head (.count (n+1)) scope (.symbol "-" :: ts) = some (.unary .negate x,rest) := by
  rw [Fuel.count,head,inner] <;> first | rfl | decide

theorem conditional (yes : Vive.C.Scalar.Parser.read (.count n) scope 1 ts = some (x, .symbol ":" :: other))
    (no : Vive.C.Scalar.Parser.read (.count n) scope 1 other = some (y,rest)) :
    suffix (.count (n+1)) scope 1 c (.symbol "?" :: ts) = some (.cond c x y, rest) := by
  rw [Fuel.count,suffix]
  simp [yes,no]

end ViveProofs.Renderer.Operands
