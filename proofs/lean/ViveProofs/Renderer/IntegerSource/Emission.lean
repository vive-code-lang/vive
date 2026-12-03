-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.IntegerSource.Block
import ViveProofs.Compiler

/-! The executable validation pass is total on the image of the
    checked integer instruction emitter. -/
namespace ViveProofs.Renderer.IntegerSource
open Vive.Core

open Native
open Vive.C (label)
open Vive.C.Statement (renderLines targets)

variable {e : Emitter} {op : IntOp} {pc dst yes no : Nat} {x y : Arg}

/-- The actual instruction in any emitter mode has a complete
    parse under every surrounding branch-target environment. -/
theorem issued (selected : Integer.checkedPlan? op = some p) :
    ∃ stmt args,
      Instructions.emitOp e plans pc (.scalar dst (.integer op x y)) yes no body gate narrow = .ok stmt ∧
      (ScalarC.homes e).operands x y dst = some args ∧ ∀ uses,
        Captured (Statement.plain uses stmt) (ScalarC.block p args (label yes) (label no)) := by
  obtain ⟨args,inputs,parse⟩ := rendered selected e x y dst yes no
  exact ⟨_,args,Compiler.renders selected e plans pc dst x y yes no body gate narrow,inputs,parse⟩

theorem whole (selected : Integer.checkedPlan? op = some p) :
    ∃ text args, ScalarC.rendered e pc dst op x y yes no = .ok text ∧
      (ScalarC.homes e).operands x y dst = some args ∧ Captured text (ScalarC.block p args (label yes) (label no)) := by
  obtain ⟨args,inputs,parse⟩ := rendered selected e x y dst yes no
  let stmt := p.render (e.arg x) (e.arg y) (e.place dst) (Vive.C.go no) ++ Vive.C.go yes
  refine ⟨renderLines [stmt],args,?_,inputs,parse (targets [stmt])⟩
  rw [ScalarC.rendered,Compiler.renders selected]
  rfl

private theorem certified {h : ScalarC.Homes} (hp : Integer.checkedPlan? op = some p) (ha : h.operands x y dst = some args)
    (read_ : text = some (ScalarC.block p args yes_ no_)) :
    (ScalarC.certify? h op x y dst yes_ no_ text).isSome := by
  unfold ScalarC.certify?
  split <;> simp_all

theorem inspected (selected : Integer.checkedPlan? op = some p) :
    (ScalarC.inspect? e pc dst op x y yes no).isSome := by
  obtain ⟨text,args,code,inputs,lex⟩ := whole (e := e) (pc := pc) (dst := dst) (x := x) (y := y)
    (yes := yes) (no := no) selected
  have cert := certified selected inputs lex.parse
  unfold ScalarC.inspect?
  split
  · simp_all
  · rename_i text_ he
    rw [code] at he
    cases Except.ok.inj he
    cases got : ScalarC.certify? _ _ _ _ _ _ _ _ <;> simp_all

/-- The executable checker succeeds exactly on the nine operations
    classified as checked, for every emitter, operand and pair of labels. -/
theorem inspect_iff (e : Emitter) (pc dst : Nat) (op : IntOp) (x y : Arg) (yes no : Nat) :
    (ScalarC.inspect? e pc dst op x y yes no).isSome = op.fn.checked := by
  rw [←Compiler.checked_plan_iff]
  cases p : Integer.checkedPlan? op with
  | some p_ => exact inspected p
  | none =>
    cases result : ScalarC.inspect? e pc dst op x y yes no with
    | none => rfl
    | some cert => have bad := cert.certificate.selected; rw [p] at bad; contradiction

end ViveProofs.Renderer.IntegerSource
