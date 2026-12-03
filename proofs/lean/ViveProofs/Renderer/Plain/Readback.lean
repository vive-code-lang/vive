-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Plain.Expressions
import ViveProofs.Renderer.IntegerSource.Emission

/-! Every issued typed integer instruction has a complete
    independent parse in exactly one of the two target grammars. -/
namespace ViveProofs.Renderer.Plain
open Vive.Core

open Native
open IntegerSource (Code Captured)
open ScalarC.Plain (expression? block certify?)
open Vive.C (go label)
open Vive.C.Scalar.Parser (parseFragment)

variable {e : Emitter} {op : IntOp} {pc dst yes no : Nat} {x y : Arg}

private theorem emitted (plain : op.fn.checked = false) :
    Instructions.emitOp e plans pc (.scalar dst (.integer op x y)) yes no body gate narrow =
      .ok (Vive.C.Statement.text (e.place dst ++ " = " ++ Integer.expression op (e.arg x) (e.arg y) ++ ";") ++ " " ++ go yes) := by
  have absent : Integer.checkedPlan? op = none := by
    rw [←Compiler.checked_plan_iff] at plain
    cases hp : Integer.checkedPlan? op <;> simp_all
  dsimp only [Instructions.emitOp]
  rw [absent]
  rfl

/-- A plain integer instruction writes the destination in one
    assignment and unconditionally transfers to its success label. -/
theorem issued (plain : op.fn.checked = false) :
    ∃ stmt args rhs,
      Instructions.emitOp e plans pc (.scalar dst (.integer op x y)) yes no body gate narrow = .ok stmt ∧
      (ScalarC.homes e).operands x y dst = some args ∧ expression? op args.left args.right = some rhs ∧
      ∀ uses, Captured (Statement.plain uses stmt) (block args.dst rhs (label yes)) := by
  obtain ⟨args,inputs,a,b,d⟩ := Operands.local_operands e x y dst (scope := {}) (fun _ _ => Operands.Outer.empty)
  have present : (expression? op args.left args.right).isSome := by rw [selected,plain]; rfl
  obtain ⟨rhs,h⟩ := Option.isSome_iff_exists.mp present
  have code := (Code.assign d ((expression a b h).power 1) (by decide)).finish yes
  refine ⟨_,args,rhs,emitted plain,inputs,h,fun uses => ?_⟩
  simpa only [Statement.append,Statement.append_text,Statement.text,Statement.jump,go,IntegerSource.jump,block,String.append_assoc] using code

private theorem certified {h : ScalarC.Homes} (args_ : h.operands x y dst = some args)
    (sel : expression? op args.left args.right = some expr) (actual : text = some (block args.dst expr pass_)) :
    (certify? h op x y dst pass_ text).isSome := by
  unfold certify?
  split
  · simp_all
  · rename_i args₂ eq
    cases Option.some.inj (args_.symm.trans eq)
    split <;> simp_all

theorem certifies (plain : op.fn.checked = false) :
    ∃ text, ScalarC.rendered e pc dst op x y yes no = .ok text ∧
      (certify? (ScalarC.homes e) op x y dst (label yes) (parseFragment text)).isSome := by
  obtain ⟨stmt,args,rhs,emit,inputs,sel,parse⟩ := issued (e := e) (pc := pc) (plans := []) (dst := dst)
    (x := x) (y := y) (yes := yes) (no := no) (body := .ordinary) (gate := none) (narrow := false) plain
  refine ⟨Vive.C.Statement.renderLines [stmt],?_,certified inputs sel (parse (Vive.C.Statement.targets [stmt])).parse⟩
  rw [ScalarC.rendered,emit]
  rfl

/-- The verifier recovers a certificate from every emitted typed
    integer statement, selecting the appropriate action grammar. -/
theorem total (e : Emitter) (op : IntOp) (pc dst : Nat) (x y : Arg) (yes no : Nat) :
    ∃ text, ScalarC.rendered e pc dst op x y yes no = .ok text ∧
      (ScalarC.inspect? e pc dst op x y yes no).isSome = op.fn.checked ∧
      (certify? (ScalarC.homes e) op x y dst (label yes) (parseFragment text)).isSome = !op.fn.checked := by
  have check := IntegerSource.inspect_iff e pc dst op x y yes no
  cases h : op.fn.checked with
  | false =>
    obtain ⟨text,out,cert⟩ := certifies (e := e) (pc := pc) (x := x) (y := y) (dst := dst) (yes := yes) (no := no) h
    exact ⟨text,out,check.trans h,cert⟩
  | true =>
    let item := (ScalarC.inspect? e pc dst op x y yes no).get (check.trans h)
    refine ⟨item.text,item.issued,check.trans h,?_⟩
    cases cert : certify? (ScalarC.homes e) op x y dst (label yes) (parseFragment item.text) with
    | none => rfl
    | some info =>
      have inconsistent := selected op info.args.left info.args.right
      rw [info.selected,h] at inconsistent
      contradiction

end ViveProofs.Renderer.Plain
