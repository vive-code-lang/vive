-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Axis
import ViveProofs.Arithmetic.Word.Evaluation
import Vive.Core.Reference.Fuel
import ViveProofs.Arithmetic.Conversion.Library
import ViveProofs.Arithmetic.Conversion.Word
import ViveProofs.ABI.Tuple.Packet
import Vive.Compiler.ValueABI.Rendered.Artifact

/-! The two result trees track the same call to the signed magnitude
    worker and both overflow checks. Execution is deterministic, so
    their results describe one Reference frame. The tuple certificate
    connects that frame to either style of public C export. -/
namespace ViveProofs.Exports.Axis

open Vive.Core Reference
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Vive.Compiler.Correspondence.Conversion (Tree inputs Program recognizeProgram?)
open Vive.Compiler.Correspondence.SignedWord (integer integer_eq)
open Vive.Compiler.ValueABI (Words entryArgs)
open ViveProofs.Arithmetic (Axis)
open ViveProofs.Arithmetic.Conversion.Scaling (natural minus)
open Vive.Compiler.ValueABI.Rendered (Export readExport)

private def forward := Test.ofCmp .lt (.input 2) (.lit 0x8000000000000000)
private def magnitude := Term.choose forward (.input 2) (.bin .sub (.lit 0) (.input 2))
private def last := Term.bin .sub (.input 1) (.lit 1)
private def length := Term.bin .mul last magnitude
private def extent := Term.bin .add length (.input 0)
private def start := Term.choose forward (.lit 0) length

private def tree (origin : Bool) : Tree :=
  let zero := Tree.accept (.word (.lit 0))
  let full := Tree.accept (.word (if origin then start else extent))
  .branch (Test.ofCmp .eq (.input 1) (.lit 0)) zero <|
    .branch (Test.ofCmp .eq (.input 0) (.lit 0)) zero <|
      .branch (Test.ofCmp .eq (.bin .mulHi last magnitude) (.lit 0))
        (.branch (Test.ofCmp .le length extent) full .reject) .reject

structure CertifiedFile (files : Vive.Source.Files) (name : String) (req : Vive.Compiler.Rendered.Request) where
  src : Surface.Translation files name
  code : Export (.framed 3 2) src.input src.selected.graph name req
  first : Program src.selected.graph code.origin.proc 3 (tree true)
  span : Program src.selected.graph code.origin.proc 4 (tree false)

def certify (files : Vive.Source.Files) (name : String) (req : Vive.Compiler.Rendered.Request) :
    Result (CertifiedFile files name req) := do
  let src ← Surface.certify files name
  let code ← readExport (.framed 3 2) src.input src.selected.graph name req
  let some first := recognizeProgram? src.selected.graph code.origin.proc 3 (tree true)
    | throw "different first row formula"
  let some span := recognizeProgram? src.selected.graph code.origin.proc 4 (tree false)
    | throw "different row span formula"
  return ⟨src,code,first,span⟩

def axis (w : Words) := Axis.ofWords (w 0) (w 1) (w 2)

private theorem nonnegative (v : Words) : forward.holds v ↔ ¬ (axis v).stride < 0 := by
  change (v 2).toNat < 2^63 ↔ ¬integer (v 2) < 0
  rw [Vive.Compiler.Correspondence.SignedWord.negative]
  omega

private theorem abs_eval (v : Words) : natural v magnitude = (axis v).stride.natAbs := by
  unfold natural magnitude
  rw [Term.eval_choose]
  change (if (v 2).toNat < 2^63 then v 2 else 0-v 2).toNat = (integer (v 2)).natAbs
  rw [integer_eq]
  have := (v 2).toNat_lt
  split
  · rfl
  · rw [UInt64.toNat_sub,show (0:UInt64).toNat = 0 from rfl]; omega

private theorem tree_eval (v : Words) (origin : Bool) :
    (tree origin).eval v = if (axis v).span < 2^64 then
      some (.word ((if origin then (axis v).first else (axis v).span).toUInt64)) else none := by
  let a := axis v
  change (tree origin).eval v = if a.span < 2^64 then
    some (.word ((if origin then a.first else a.span).toUInt64)) else none
  have count : (Test.ofCmp .eq (.input 1) (.lit 0)).holds v ↔ a.count = 0 := Iff.rfl
  have width : (Test.ofCmp .eq (.input 0) (.lit 0)).holds v ↔ a.width = 0 := Iff.rfl
  simp only [tree,Tree.eval,count,width]
  by_cases empty : a.empty
  · simp only [Axis.span,Axis.first,empty,↓reduceIte,ite_self]
    rcases empty with c | w
    · simp [c]; rfl
    · simp [w]; rfl
  have last_ : natural v last = a.count-1 := minus rfl rfl (by unfold Axis.empty at empty; omega)
  have size : a.width < 2^64 := (v 0).toNat_lt
  have prod : natural v length = a.travel % 2^64 := by
    change ((last.eval v)*(magnitude.eval v)).toNat = _
    rw [UInt64.toNat_mul,← natural,← natural,last_,abs_eval]; rfl
  have high : (Test.ofCmp .eq (.bin .mulHi last magnitude) (.lit 0)).holds v ↔ a.travel < 2^64 := by
    change (IR.Bin.eval .mulHi _ _).toNat = 0 ↔ _
    rw [Arithmetic.Word.eval_eq,Arithmetic.Word.meaning,← natural,← natural,last_,abs_eval]
    change a.travel / 2^64 = 0 ↔ _; omega
  have sum : natural v extent = (natural v length + a.width) % 2^64 := UInt64.toNat_add ..
  have carry : (Test.ofCmp .le length extent).holds v ↔ natural v length ≤ natural v extent := Iff.rfl
  have select_ : natural v start = if a.stride < 0 then natural v length else 0 := by
    unfold natural start; rw [Term.eval_choose]
    by_cases h : (axis v).stride < 0 <;> simp [nonnegative,a,h]
    rfl
  have both := not_or.mp empty
  simp only [high,carry,both.1,both.2,
    Axis.span,Axis.first,empty,↓reduceIte]
  by_cases fits : a.travel + a.width < 2^64
  · rw [if_pos (by omega),if_pos (by omega),if_pos fits]
    simp only [Vive.Compiler.Correspondence.Conversion.Expression.eval,Option.some.injEq,Value.word.injEq]
    apply UInt64.toNat_inj.mp
    cases origin <;> simp only [Bool.false_eq_true,↓reduceIte,UInt64.toNat_ofNat']
    · change natural v extent = (a.travel + a.width) % 2^64
      omega
    · change natural v start = (if a.stride < 0 then a.travel else 0) % 2^64
      rw [select_,prod]; split <;> rfl
  · rw [if_neg fits]
    split <;> (try split) <;> first | rfl | omega

open Vive.Compiler.Correspondence.Lexical (emitted)
open Vive.Compiler.Optimization (observed)
open ABI.Tuple Vive.C.Scalar

private theorem present {i : Nat} {slots : Slots} (h : slots[i]! = some x) :
    slots[i]? = some (some x) := by
  have fit := Ownership.inFrame h
  rw [getElem?_pos slots i fit,← getElem!_pos slots i fit,h]

variable (c : CertifiedFile files name req)

theorem reference (w : Words) :
    ∃ slots, Machine.exec c.src.selected.graph policy c.first.fuel
      (Machine.frame c.code.origin.proc (entryArgs 3 5 w)) [] mem =
        .ok (.returned (axis w).packet.isSome slots,mem) ∧
      (∀ xs, (axis w).packet = some xs → emitted 3 2 (some xs) slots) := by
  have ready := ABI.Tuple.word_inputs (records := c.src.selected.graph.records) c.code.origin.physical w
  obtain ⟨ok,s,ran,first⟩ := Arithmetic.Conversion.program (extra := 0) (policy := policy) (m := mem) c.first ready
  obtain ⟨_,_,other,span⟩ := Arithmetic.Conversion.program (extra := 0) (policy := policy) (m := mem) c.span ready
  cases Machine.exec_unique ran other
  simp only [Nat.zero_add] at ran
  have args : axis (inputs (entryArgs 3 5 w)) = axis w := by
    have read (i : Nat) (room : i < 3) : inputs (entryArgs 3 5 w) i = w i := by
      unfold inputs; rw [ABI.Tuple.input_at (k := 2) w i room]; rfl
    simp [axis,read]
  change Arithmetic.Conversion.Publishes 3 ((tree true).eval (inputs (entryArgs 3 5 w))) ok s at first
  change Arithmetic.Conversion.Publishes 4 ((tree false).eval (inputs (entryArgs 3 5 w))) ok s at span
  rw [tree_eval,args] at first span
  by_cases fit : (axis w).span < 2^64
  · simp only [fit,↓reduceIte,Bool.false_eq_true] at first span
    have yes : ok = true := first.1
    have left := present (first.2 yes)
    have right := present (span.2 yes)
    rw [yes] at ran
    simp only [Axis.packet,fit,↓reduceIte,Option.isSome_some]
    refine ⟨s,ran,?_⟩
    intro xs e
    cases e
    refine ⟨by simp,?_⟩
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> assumption
  · simp only [fit,↓reduceIte] at first
    have no : ok = false := first.1
    rw [no] at ran
    simp only [Axis.packet,fit,↓reduceIte,Option.isSome_none]
    exact ⟨s,ran,by simp⟩

/-- The wrapper returns at some budget. Every return publishes the minimum
    origin and span, or refuses without changing the caller on overflow. -/
theorem exported (w : Words)
    (ranges : DestinationsOK c.code.call.public_.adapter dst)
    (objects : Objects c.code.call.public_.adapter dst caller) :
    let style := req.options.valueRoots.contains req.symbol
    let invoke := run c.code.call w dst caller
    let result := fun output => Reply style 2 dst caller output (axis w).packet
    (∃ fuel, result (invoke fuel)) ∧ ∀ fuel ok fields store,
      invoke fuel = .returned ok fields store → result (.returned ok fields store) := by
  obtain ⟨slots,ran,emit⟩ := reference c w (policy := {}) (mem := {})
  let observation := observed 5 (.returned (axis w).packet.isSome slots)
  have publish {style output} (rec : Receipt style dst caller 3 2 output observation) :
      Reply style 2 dst caller output (axis w).packet := by
    unfold observation at rec
    cases e : (axis w).packet with
    | none => rw [e] at rec; exact rec
    | some xs => rw [e] at rec; exact reply (emit xs e) rec
  have source : Renderer.Optimization.Completed c.src.selected.graph c.code.origin.proc {}
      (entryArgs 3 5 w) {} observation {} := ⟨_,_,ran,by rw [c.code.origin.physical.1]; rfl⟩
  have step := direct_within (policy := {}) (m := {}) (w := w) c.code.call objects ranges
  obtain ⟨_,fuel,rec⟩ := delayed_receipt c.code.origin c.code.call.body step source
  refine ⟨⟨fuel,publish rec⟩,?_⟩
  intro budget ok fields store finished
  obtain ⟨_,_,_,covered⟩ := step budget
  obtain ⟨_,⟨_,_,other,rfl⟩,hit⟩ := receipt_reference c.code.origin c.code.call.body covered finished
  cases Machine.exec_unique ran other
  rw [c.code.origin.physical.1] at hit
  exact publish hit

end ViveProofs.Exports.Axis
