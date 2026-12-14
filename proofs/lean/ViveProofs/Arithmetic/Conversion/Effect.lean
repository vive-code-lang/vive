-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine
import ViveProofs.Arithmetic.Conversion.Model
import ViveProofs.Arithmetic.Conversion.Range
import ViveProofs.Arithmetic.Floating.Truncation

/-!
# Exact physical effect of a symbolic conversion instruction

A resolved operand denotes its actual Reference value. Evaluation
of the instruction therefore produces the symbolic destination on
the selected success edge, or the original slots on refusal. The
bit-width test agrees exactly with the binary32 import condition.
Selections use the same lexical word comparison as explicit branches.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open FrameOccupancy.Composition (Inputs Shaped layout)
open Vive.Compiler.Correspondence.Lexical (Term Test wordOrder? wordOrder_value)
open Floating (word_exact)

variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {i : Nat}

def pass (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (a : Action) :=
  match a.test with | none => true | some c => decide (c.holds vars)

def commit (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (slots : Slots) (a : Action) : Slots :=
  match a.write with | none => slots | some (i, expr) => slots.set! i (some (expr.eval vars))

def effect (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (slots : Slots) (a : Action) (mem : Memory) : Effect :=
  if pass vars a then ⟨true, commit vars slots a, mem⟩ else ⟨false, slots, mem⟩

theorem Model.commit_of (model : Model vars tbl slots relation)
    (allow : ∀ expr, relation expr (some (expr.eval vars))) (a : Action) :
    Model vars (update tbl a) (commit vars slots a) relation := by
  unfold update Conversion.commit
  cases a.write with
  | none => exact model
  | some pair => exact model.install pair.1 (allow pair.2)

theorem Model.commit (model : Model vars tbl slots) (a : Action) :
    Model vars (update tbl a) (commit vars slots a) := model.commit_of (fun _ => rfl) a

theorem limits_iff (p : Precision) (x : Term) :
    pass vars ⟨write_, limits p x⟩ ↔ (x.eval vars).toNat < 2 ^ p.width := by
  cases p with
  | binary64 => exact ⟨fun _ => (x.eval vars).toNat_lt, fun _ => rfl⟩
  | binary32 =>
    have test : pass vars ⟨write_, some (Test.ofCmp .le x (.lit 0xffffffff))⟩ ↔ (x.eval vars).toNat < 2^32 := by
      change decide ((x.eval vars).toNat ≤ 4294967295) ↔ (x.eval vars).toNat < 4294967296
      simp only [decide_eq_true_eq]
      omega
    unfold limits
    dsimp only
    split
    · split
      · rename_i known
        exact ⟨fun _ => of_decide_eq_true known, fun _ => rfl⟩
      · exact test
    · exact test

private theorem entered_word {x : Arg} (got : readArg slots x = .ok w) : readInteger slots x = .ok w := by
  cases x with
  | lit => exact got
  | reg i =>
    obtain ⟨value,live,eq⟩ := Result.bind_ok got
    cases value <;> try contradiction
    rw [readInteger, live]
    exact eq

theorem cast_value (dst : IntDomain) (t : Term) : (castResult dst t).eval vars = integerValue dst (t.eval vars) := by
  simp only [castResult,integerValue]
  split <;> rfl

namespace Truncation
open ViveProofs.Arithmetic.Floating.Truncation (Interprets words formula_exact reference)
open Vive.Compiler.Correspondence.Conversion.Truncation (symbolic test value)
open Vive.Compiler.Correspondence.Lexical (Inputs)

private def bit (b : Bool) : UInt64 := if b then 1 else 0

theorem symbol_reads (v : Inputs) :
    Interprets symbolic (fun x a => x.eval v = a) (fun x a => x.eval v = bit a) := by
  constructor
  · intro; rfl
  · intro x a y b f l r
    simp only [symbolic,Term.eval,l,r]
  · intro x a y b f l r
    simp [symbolic,Term.eval_choose,Test.holds_cmp,l,r,Term.eval,bit]
  · intro x a y b l r
    simp only [symbolic,Term.eval,IR.Bin.eval,l,r]
    cases a <;> cases b <;> rfl
  · intro x a y b l r
    simp only [symbolic,Term.eval,IR.Bin.eval,l,r]
    cases a <;> cases b <;> rfl
  · intro k j x a y b h l r
    cases j <;> simp [symbolic,Term.eval_choose,Test.holds_cmp,h,l,r,Term.eval,IR.Cmp.eval,bit]

theorem checked_value {bits : Term} (valid : Representable dom) (raw : Raw p)
    (arg : bits.eval vars = raw.toNat.toUInt64) :
    (if (test p dom bits).holds vars then some ((value p dom bits).eval vars) else none) =
      (Reference.truncate? p dom raw).map (integerValue dom) := by
  obtain ⟨refused,output⟩ := (symbol_reads vars).read (p:=p) (d:=dom) arg
  rw [reference,←formula_exact valid]
  simp only [test,value,Test.holds_cmp,Term.eval,cast_value,refused,output]
  cases words.refuses p raw.toNat.toUInt64 (Vive.Core.Truncation.range p dom) <;> rfl

end Truncation

private theorem octet_bits (w : UInt64) : intWord (IntDomain.octet.rep.decode w) = w.toUInt8.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [intWord,IntRep.decode,IntDomain.octet,IntDomain.full,IntRep.bits,IR.WordWidth.bits,IntRep.lower]
  omega

private theorem bits_result (dst : IntDomain) (t : Term) :
    (bitsResult dst t).eval vars = Reference.integerValue dst ((widen dst.rep t).eval vars) := by
  simp only [bitsResult,Reference.integerValue]
  split
  · rename_i byte
    cases beq_iff_eq.mp byte
    simp only [Expression.eval,widen_eval,octet_bits]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [UInt64.toNat_toUInt8,UInt8.toNat_toUInt64,Nat.mod_mod]
  · rfl

theorem entered_integer (read : WordReads vars tbl slots) (bytes : OctetReads vars tbl slots)
    (hit : tbl.integer? x = some t) : readInteger slots x = .ok (t.eval vars) := by
  unfold Table.integer? at hit
  cases word : tbl.word? x with
  | some r =>
    simp only [word] at hit
    cases Option.some.inj hit
    exact entered_word (read word)
  | none =>
    rw [word] at hit
    cases x <;> try contradiction
    case reg i =>
      cases found : tbl.get i <;> simp [found] at hit
      case some e =>
        cases e <;> try contradiction
        case octet y =>
          cases Option.some.inj hit
          have held := bytes found
          simp only [readInteger,liveAt,held,bind,Except.bind,pure,Except.pure,Vive.Compiler.Correspondence.Lexical.Term.eval,octet_bits]

theorem Model.scalar (model : Model vars tbl slots) (step : scalar? tbl d op = some action) :
    ∃ expr, action.write = some (d, expr) ∧
      scalarResult slots op = .ok (if pass vars action then some (expr.eval vars) else none) := by
  cases op <;> try contradiction
  all_goals simp [scalar?, bind, Option.bind_eq_some] at step
  case fromBits p a =>
    obtain ⟨x, w, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    simp only [limits_iff, scalarResult, model.word w, pure, Except.pure, bind, Except.bind]
    split <;> rfl
  case binary =>
    obtain ⟨_, x, _, y, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    rw [scalarResult, model.float x, model.float y]
    rfl
  case fma =>
    obtain ⟨_, x, _, y, _, z, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    rw [scalarResult, model.float x, model.float y, model.float z]
    rfl
  case bits =>
    obtain ⟨_, got, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    rw [scalarResult, model.float got, bits_value]
    rfl
  all_goals
    obtain ⟨_, got, rfl⟩ := step
    refine ⟨_, rfl, ?_⟩
    rw [scalarResult]
    first | rw [model.float got] | rw [entered_integer model.word model.octets got] | rw [model.live got]
    rfl

def IntegerWrite (a : Action) : Prop :=
  match a.write with
  | none | some (_, .word _) | some (_, .octet _) => True
  | _ => False

private theorem integer (read : WordReads vars tbl slots) (bytes : OctetReads vars tbl slots) (step : integer? tbl d op x y = some a) :
    IntegerWrite a ∧ runOp policy slots m (.scalar d (.integer op x y)) = .ok (effect vars slots a m) := by
  unfold integer? at step
  obtain ⟨v,get,h⟩ := Option.bind_eq_some.mp step
  have first := entered_integer read bytes get
  cases hit : wordOrder? op <;> simp only [hit] at h
  case some cmp =>
    obtain ⟨w,got,out⟩ := Option.bind_eq_some.mp h
    cases Option.some.inj out
    have second := entered_integer read bytes got
    obtain ⟨dst,evaluate⟩ := wordOrder_value hit (v.eval vars) (w.eval vars)
    refine ⟨True.intro,?_⟩
    simp [runOp,scalarResult,first,second,bind,Except.bind,pure,Except.pure,evaluate,
      integerValue,dst,show IntDomain.word ≠ .octet by decide,Conversion.effect,assign,pass,commit,
      Expression.eval,Term.eval_choose,Test.holds_cmp,Term.eval]
  split at h <;> try contradiction
  subst y
  have second : readInteger slots (.lit 0) = .ok 0 := rfl
  obtain ⟨fn,src,dst⟩ := op
  cases fn <;> try contradiction
  case bits =>
    cases Option.some.inj h
    constructor
    · by_cases byte : dst = .octet <;> simp [IntegerWrite,assign,bitsResult,byte]
    · simp [runOp,scalarResult,first,second,bind,Except.bind,pure,Except.pure,bits_eval,
        Conversion.effect,assign,pass,commit,bits_result]
  case cast =>
    dsimp at h
    split at h <;> try contradiction
    rename_i valid
    cases Option.some.inj h
    constructor
    · by_cases byte : dst = .octet <;> simp [IntegerWrite,castResult,byte]
    · by_cases admit : (castTest src dst (widen src v)).holds vars <;>
        simp [admit,runOp,scalarResult,first,second,bind,Except.bind,pure,Except.pure,cast_widen src valid v,
        Conversion.effect,pass,commit,cast_value]

private theorem truncates (read : PatternReads vars tbl slots)
    (step : Vive.Compiler.Correspondence.Conversion.Truncation.read? tbl d p dom i = some a) :
    IntegerWrite a ∧ runOp policy slots m (.scalar d (.toInt p dom i)) = .ok (effect vars slots a m) := by
  unfold Vive.Compiler.Correspondence.Conversion.Truncation.read? at step
  obtain ⟨fp,got,step⟩ := Option.bind_eq_some.mp step
  split at step <;> try contradiction
  rename_i bits source
  obtain ⟨raw,input,same⟩ := read got source
  simp only [guard] at step
  split at step <;> try contradiction
  rename_i valid
  cases Option.some.inj step
  constructor
  · by_cases byte : dom = .octet <;> simp [IntegerWrite,Truncation.value,castResult,byte]
  · simp only [runOp,scalarResult,input,bind,Except.bind,pure,Except.pure,Conversion.effect,pass,decide_eq_true_eq]
    rw [←Truncation.checked_value valid raw same]
    by_cases admitted : (Truncation.test p dom bits).holds vars <;> simp [admitted,Conversion.commit]

theorem classify (read : WordReads vars tbl slots) (bytes : OctetReads vars tbl slots)
    (patterns : PatternReads vars tbl slots) (step : action? tbl op = some a) :
    (∃ d scalar, op = .scalar d scalar ∧ scalar? tbl d scalar = some a) ∨
      ((∀ d scalar, op = .scalar d scalar → scalar.arithmetic = false) ∧ IntegerWrite a ∧ runOp policy slots m op = .ok (effect vars slots a m)) := by
  cases op <;> try contradiction
  case scalar d op =>
    cases op <;> try exact .inl ⟨_,_,rfl,step⟩
    case integer => exact .inr ⟨by intro _ _ eq; cases eq; rfl,integer read bytes step⟩
    case toInt => exact .inr ⟨by intro _ _ eq; cases eq; rfl,truncates patterns step⟩
  all_goals refine .inr ⟨by intros; contradiction, ?_⟩
  all_goals simp [action?, bind, Option.bind_eq_some] at step
  case set | countZeros =>
    obtain ⟨_, got, rfl⟩ := step
    refine ⟨True.intro, ?_⟩
    rw [runOp, read got]
    rfl
  case bin =>
    obtain ⟨_, x, _, y, rfl⟩ := step
    refine ⟨True.intro, ?_⟩
    rw [runOp, read x, read y]
    rfl
  case cmp op _ _ =>
    obtain ⟨a, x, b, y, rfl⟩ := step
    refine ⟨True.intro, ?_⟩
    rw [runOp, read x, read y]
    simp only [Conversion.effect, pass, Test.holds_cmp, decide_eq_true_eq, Conversion.commit, bind, Except.bind, pure, Except.pure]
    cases op.eval (a.eval vars) (b.eval vars) <;> rfl
  case select op _ _ _ _ _ =>
    obtain ⟨a, x, b, y, _, t, _, n, rfl⟩ := step
    refine ⟨True.intro, ?_⟩
    cases win : op.eval (a.eval vars) (b.eval vars) <;>
      simp [runOp, read x, read y, read t, read n, win,
        Conversion.effect, Conversion.commit, pass, assign, Expression.eval, Term.eval_choose, Test.holds_cmp,
        bind, Except.bind, pure, Except.pure]

theorem Model.effect (model : Model vars tbl slots) (step : action? tbl op = some a) :
    runOp policy slots m op = .ok (effect vars slots a m) := by
  rcases classify model.word model.octets model.patterns step with ⟨_, _, rfl, scalar_⟩ | ⟨_, _, ran⟩
  · obtain ⟨expr, e, result⟩ := model.scalar scalar_
    unfold Conversion.effect
    rw [runOp, result]
    split <;> simp [Conversion.commit, e, bind, Except.bind, pure, Except.pure]
  · exact ran

theorem advance_action {q : CheckedProc} {pc : Nat} (site : q.code[pc]? = some (.step op y n)) (compute : action? tbl op = some a)
    (ran : runOp policy slots m op = .ok (effect vars slots a m)) :
    Machine.advance p policy ⟨q, pc, slots⟩ stack m =
      .ok (.next (if pass vars a then ⟨q, y, commit vars slots a⟩ else ⟨q, n, slots⟩) stack m) := by
  cases op <;> try contradiction
  all_goals
    cases h : pass vars a <;> simp [Machine.advance, site, ran, effect, h, pure, Except.pure, bind, Except.bind]

end ViveProofs.Arithmetic.Conversion
