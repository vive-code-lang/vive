-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.IntegerSource.Plan

/-! Reparse the complete braced block, its local declaration, all
    computation and refinement actions, and both continuation labels. -/
namespace ViveProofs.Renderer.IntegerSource
open Vive.Core

open Native
open Operands (Simple labels target control)
open Vive.C (label go)
open Vive.C.Scalar (Token Tokens Fragment)
open Vive.C.Statement (Targets)
open Statement (plain)

/-- The external token reader consumes exactly the standalone
    text at any offset inside a worker. -/
def Captured (source : String) (fragment : Fragment) :=
  ∃ ts, Vive.C.Scalar.Lexer.tokenize source = some ts ∧
    ∀ tail, Vive.C.Scalar.Parser.fragment (ts++tail) = some (fragment,tail)

theorem Captured.parse (h : Captured src f) : Vive.C.Scalar.Parser.parseFragment src = some f := by
  obtain ⟨ts,text,rules⟩ := h
  have complete := rules []
  rw [List.append_nil] at complete
  simp [Vive.C.Scalar.Parser.parseFragment,text,complete]

private theorem Body.unbraced (body : Body {} ts rows) (yes : Nat) (tail : Tokens) :
    Vive.C.Scalar.Parser.fragment ((ts ++ labels yes) ++ tail) = some (⟨[],rows,label yes⟩,tail) := by
  let rest := labels yes ++ tail
  have stop : Vive.C.Scalar.Parser.action {} rest = none := two_names "goto" (label yes) _
  have keep := body.consume (n := (ts++rest).length) (by simp) stop
  have open_ : ∀ other, ts++rest ≠ .symbol "{" :: other := by
    intro other eq
    cases body with
    | empty => simp [rest,labels] at eq
    | @step xs _ next _ one _ =>
      have h := one (next++rest)
      rw [←List.append_assoc,eq] at h
      have bad : Vive.C.Scalar.Parser.action {} (.symbol "{" :: other) = none := rfl
      rw [bad] at h
      contradiction
  rw [List.append_assoc,Vive.C.Scalar.Parser.fragment]
  · unfold rest at keep
    rw [Vive.C.Fuel.length, Vive.C.Fuel.tokens, Nat.one_mul, Nat.add_zero, keep]
    simp [target]
  · exact open_

theorem Code.finish (h : Code {} src rows) (yes : Nat) : Captured (src ++ jump yes) ⟨[],rows,label yes⟩ := by
  obtain ⟨ts,lex,last,steps⟩ := h
  exact ⟨_,Lexer.tokenize_iff.mpr (lex.append (control yes) (last _)),steps.unbraced yes⟩

theorem Code.enclose (body : Code scope src rows) (r : IntRep) (yes : Nat) :
    Captured ("{ " ++ r.ctype ++ " value; " ++ src ++ "}" ++ jump yes) ⟨[.fixed r],rows,label yes⟩ := by
  obtain ⟨ts,lex,last,actions⟩ := body
  have opening : Lexer.Lexed "{" [.symbol "{"] := Lexer.tokenize_iff.mp rfl
  have value : Lexer.Lexed "value;" [.name "value",.symbol ";"] := Lexer.tokenize_iff.mp rfl
  have close : Lexer.Lexed "}" [.symbol "}"] := Lexer.tokenize_iff.mp rfl
  have head_ := ((opening.spaced (type_name r)).spaced value).spaced lex
  have foot := close.followed (control yes) (c := '}') rfl (by decide)
  have text := head_.append foot (Lexer.separated _ (c := '}') (by decide))
  refine ⟨[.symbol "{",.name r.ctype,.name "value",.symbol ";"] ++ ts ++ .symbol "}" :: labels yes,?_,?_⟩
  · simpa only [jump,String.append_assoc,List.cons_append,List.nil_append] using Lexer.tokenize_iff.mpr text
  intro tail
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using actions.brace (type_checked r) (target yes tail)

theorem plan (selected : Integer.checkedPlan? op = some p)
    (args : ScalarC.Operands) (a : Simple sa args.left scope) (b : Simple sb args.right scope)
    (dst : Simple sd (.load (.outer args.dst)) scope) (uses : Targets) (yes no : Nat) :
    Captured (plain uses (p.render sa sb sd (go no) ++ go yes)) (ScalarC.staged p args (label yes) (label no)) := by
  obtain ⟨_,_,guard_,step⟩ := selected_valid selected
  have x := casted p.src a
  have y := casted p.rightRep b
  have commit := Code.assign dst (temp.power 1) (by decide)
  have good : plain uses (go yes) = jump yes := Statement.jump uses _
  by_cases convert : p.checksSource
  · have assign := Code.assign temp ((casted p.dst.rep x).power 1) (by decide)
    have body := ((refinements x p.sourceDomain uses no true).concat assign).concat commit
    simpa only [Integer.CheckedPlan.render,ScalarC.staged,if_pos convert,Statement.append,Statement.text,
      Statement.text_append,Statement.append_text,good,String.append_assoc] using body.enclose p.dst.rep yes
  · have computation := guarded guard_ x y no (stage step x y uses no)
    have body := (computation.concat (refinements temp p.dst uses no)).concat commit
    simpa only [Integer.CheckedPlan.render,ScalarC.staged,if_neg convert,Statement.append,Statement.text_append,
      Statement.append_text,good,String.append_assoc] using body.enclose p.dst.rep yes

private theorem divisor_zero {homes : ScalarC.Homes} (h : homes.operands x y dst = some args) :
    args.right = .literal .u64 0 ↔ y = .lit 0 := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨right,arg,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  cases Option.some.inj h
  cases y with
  | lit n =>
    cases Option.some.inj arg
    simp [←UInt64.toNat_inj]
    omega
  | reg i =>
    obtain ⟨_,_,arg⟩ := Option.bind_eq_some.mp arg
    cases Option.some.inj arg
    split <;> simp

theorem rendered (selected : Integer.checkedPlan? op = some p) (e : Emitter) (x y : Arg) (dst yes no : Nat) :
    ∃ args, (ScalarC.homes e).operands x y dst = some args ∧ ∀ uses,
      Captured (plain uses (e.checkedInteger p x y dst yes no))
        (ScalarC.block p args (label yes) (label no)) := by
  obtain ⟨args,h,a,b,d⟩ := Operands.local_operands e x y dst available
  refine ⟨args,h,fun uses => ?_⟩
  simp only [Emitter.checkedInteger, ScalarC.block, divisor_zero h]
  split
  · simpa only [Statement.jump,String.empty_append] using Code.empty.finish no
  · exact plan selected args a b d uses yes no

end ViveProofs.Renderer.IntegerSource
