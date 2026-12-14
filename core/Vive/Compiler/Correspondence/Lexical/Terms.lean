-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison.Proof
import Vive.Compiler.Correspondence.Equality

/-! Symbolic values in one span of Reference execution. A term names
    original inputs, constants and computed words. An instruction may
    copy or overwrite a register without changing a term's meaning. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (IntOp IntDomain)
open Core.IR

abbrev Inputs := Nat → UInt64

instance (r : WordRelation) (a b : Nat) : Decidable (r.holds a b) := by
  cases r <;> unfold WordRelation.holds <;> infer_instance

inductive Term where
  | lit (w : UInt64)
  | input (i : Nat)
  | count (side : BitEnd) (x : Term)
  | bin (op : Bin) (a b : Term)
  | quotient (rem : Bool) (a b : Term)
  | select (test : WordRelation) (lhs rhs yes no : Term)
  | extend (rep : Core.IntRep) (value : Term)
  deriving Inhabited, DecidableEq

def div (rem : Bool) (a b : UInt64) : UInt64 := if rem then a%b else a/b

def Term.eval (v : Inputs) : Term → UInt64
  | .lit w => w
  | .input i => v i
  | .count side x => side.count (x.eval v)
  | .bin op x y => op.eval (x.eval v) (y.eval v)
  | .extend rep x => Core.intWord (rep.decode (x.eval v))
  | .quotient rem x y => div rem (x.eval v) (y.eval v)
  | .select test a b x y =>
    if test.holds (a.eval v).toNat (b.eval v).toNat then x.eval v else y.eval v

def Term.ofArg : Arg → Term
  | .lit x => .lit x
  | .reg i => .input i

def Term.literal? : Term → Option UInt64
  | .lit w => some w
  | _ => none

theorem Term.read_literal {x : Term} (h : x.literal? = some w) : x.eval v = w := by
  cases x <;> simp_all [literal?,eval]

def Term.binary (op : Bin) (a b : Term) : Term :=
  if op = .sub ∧ b = .lit 0 then a else
  match a.literal?, b.literal? with
  | some x, some y => .lit (op.eval x y)
  | _, _ => .bin op a b

@[simp] theorem Term.eval_binary (op : Bin) (a b : Term) :
    (binary op a b).eval v = op.eval (a.eval v) (b.eval v) := by
  unfold binary
  split
  · rename_i eq
    simp [eq.1,eq.2,eval,Bin.eval]
  split
  · rename_i x y l r
    simp [eval,read_literal l,read_literal r]
  · rfl

def Term.divide (rem : Bool) (a b : Term) : Term :=
  match a.literal?, b.literal? with
  | some x, some y => .lit (div rem x y)
  | _, _ => .quotient rem a b

@[simp] theorem Term.eval_divide (rem : Bool) (a b : Term) :
    (divide rem a b).eval v = div rem (a.eval v) (b.eval v) := by
  unfold divide
  split
  · rename_i x y l r
    simp [eval,read_literal l,read_literal r]
  · rfl

structure Test where
  relation : WordRelation
  left : Term
  right : Term
  deriving DecidableEq, Inhabited

def Test.holds (v : Inputs) (t : Test) :=
  t.relation.holds (t.left.eval v).toNat (t.right.eval v).toNat

instance (v : Inputs) (t : Test) : Decidable (t.holds v) := by unfold Test.holds; infer_instance

def Test.flip (t : Test) : Test := ⟨t.relation.flip,t.right,t.left⟩

theorem Test.holds_flip {t : Test} (h : t.holds v) : t.flip.holds v := WordRelation.flip_sound h

def opposite : WordRelation → WordRelation
  | .equal => .different | .different => .equal
  | .less => .atLeast | .atLeast => .less
  | .greater => .atMost | .atMost => .greater

theorem opposite_iff (r : WordRelation) (a b : Nat) : (opposite r).holds a b ↔ ¬ r.holds a b := by
  cases r <;> simp [opposite,WordRelation.holds]

def Test.other (t : Test) : Test := {t with relation := opposite t.relation}

theorem Test.holds_other (t : Test) : t.other.holds v ↔ ¬t.holds v := opposite_iff _ _ _

def Test.ofCmp (cmp : Cmp) (a b : Term) : Test := ⟨cmp.edge true, a, b⟩

theorem Test.holds_cmp (cmp : Cmp) (a b : Term) :
    (ofCmp cmp a b).holds v ↔ cmp.eval (a.eval v) (b.eval v) = true :=
  cmp.edge_iff true _ _

/-- Integer comparisons on the full unsigned representation can materialize
    the same test as a word branch. -/
def wordOrder? (op : IntOp) : Option Cmp :=
  if op.src = IntDomain.word.rep ∧ op.dst = .word then
    match op.fn with
    | .eq => some .eq | .lt => some .lt | .le => some .le
    | _ => none
  else none

theorem wordOrder_value {op : IntOp} (hit : wordOrder? op = some cmp) (x y : UInt64) :
    op.dst = .word ∧ op.eval x y = some (if cmp.eval x y then 1 else 0) := by
  unfold wordOrder? at hit
  split at hit <;> try contradiction
  rename_i reps
  obtain ⟨src,dst⟩ := reps
  refine ⟨dst,?_⟩
  cases f : op.fn <;> simp [f] at hit
  all_goals subst cmp
  all_goals simp +decide [IntOp.eval,Cmp.eval,src,dst,f,IntDomain.decode_word,
    ←UInt64.toNat_inj,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  all_goals split <;> (try split) <;> first | decide | omega

/-- Normalize comparator orientation when the result is materialized. -/
def Term.choose (test : Test) (yes no : Term) : Term :=
  match test.left.literal?, test.right.literal? with
  | some x, some y => if test.relation.holds x.toNat y.toNat then yes else no
  | _, _ =>
    match test.relation with
    | .different => .select .equal test.left test.right no yes
    | .greater => .select .less test.right test.left yes no
    | .atLeast => .select .atMost test.right test.left yes no
    | op => .select op test.left test.right yes no

theorem Term.eval_choose (t : Test) (yes no : Term) :
    (choose t yes no).eval v = if t.holds v then yes.eval v else no.eval v := by
  unfold choose
  split
  · rename_i x y l r
    unfold Test.holds
    simp only [read_literal l,read_literal r]
    split <;> rfl
  · rcases t with ⟨op,x,y⟩
    cases op <;> simp [Test.holds,eval,WordRelation.holds]

end Vive.Compiler.Correspondence.Lexical
