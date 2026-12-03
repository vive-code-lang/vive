-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Syntax

/-! Recover the block from the actual C statement under the
    enclosing function’s target environment. -/
namespace ViveProofs.Renderer.ByteAccess
open Vive.Core

open Native (AccessBounds)
open Native.ByteAccess (Index)
open BitDemand (Footprint)
open ByteIO (Form)
open Vive.C (Statement go)
open Renderer.Statement (plain)

@[local simp] private theorem string (s : String) : toString s = s := rfl

@[local simp] private theorem branch (uses : Vive.C.Statement.Targets) (n : Nat) :
    plain uses (go n) = jump n := by simp [go,Vive.C.label,jump]

private theorem inline_op (a : Names) (form : Form) (required : List Test)
    (checks : List String) (eq : checks = required.map (Test.code a)) :
    let success := transfer a form ++ " " ++ go yes
    plain uses (if checks.isEmpty then success else
      "if (!(" ++ String.intercalate " && " checks ++ ")) " ++ go no ++ " " ++ success) =
        direct a form required yes no := by
  subst checks
  cases required <;> simp [direct]

private theorem positive (a : Names) (b : AccessBounds) :
    (b.test? (Test.byteRoom.code a)).toList = (need b).map (Test.code a) := by
  cases b <;> rfl

private def extentText (a : Names) (l : ByteLayout) : Arg → Option String
  | .lit n => (l.literalEnd? n).map (fun stop => (Test.tooShort stop).code a)
  | .reg _ => if l == .u8 then some (Test.atEnd.code a) else some ((Test.field l.bytes).code a)

private theorem negative (a : Names) (l : ByteLayout) (arg : Arg) :
    extentText a l arg = (short l arg).map (Test.code a) := by
  cases arg with
  | lit => simp [short,extentText,Function.comp_def]
  | reg => simp only [short,extentText]; split <;> rfl

theorem read_source (uses : Vive.C.Statement.Targets) (dst view : String)
    (i : Index) (f : Footprint) (octets : Bool) (yes no : Nat) :
    Source {view, pos := i.expression, dst} .load octets yes no
      (plain uses (Native.ByteAccess.read dst view i f octets yes no)) (readPlan i f octets) := by
  let a : Names := {view, pos := i.expression, dst}
  unfold Native.ByteAccess.read
  dsimp only [Id.run,bind,pure,Id.instMonad]
  by_cases direct_ : (!octets && f.logical == .u8)
  · simp only [direct_,ite_true,readPlan,Source]
    exact inline_op a .load _ _ (positive a i.bounds)
  simp only [direct_,Bool.false_eq_true,ite_false,readPlan]
  split
  · rename_i text found
    change extentText a f.logical i.original = some text at found
    rw [negative] at found
    obtain ⟨test,hit,rfl⟩ := Option.map_eq_some.mp found
    rw [hit]
    refine ⟨_,ByteIO.parse_read ..,?_⟩
    rw [Renderer.Statement.join]
    cases i.bounds <;> simp [entry,exit,guardLines,refusal,Function.comp_def,pointer,shifted] <;> rfl
  · rename_i absent
    change ∀ val, extentText a f.logical i.original = some val → False at absent
    rw [negative] at absent
    cases got : short f.logical i.original with
    | none => exact branch ..
    | some test => exact (absent _ (by rw [got]; rfl)).elim

private theorem write_positive (a : Names) (b : AccessBounds) (fits : Bool) :
    (b.test? (Test.byteRoom.code a)).toList ++ (if fits then [] else [Test.byteFits.code a]) =
      (need b ++ byte fits).map (Test.code a) := by
  rw [List.map_append,positive]
  cases fits <;> rfl

private theorem check_lines (a : Names) (tests : List Test) (words : List String)
    (same : words = tests.map (Test.code a)) :
    (if words.isEmpty then [] else
      [Vive.C.Statement.text "  if (" ++ Vive.C.Statement.text (String.intercalate " || " words) ++ Vive.C.Statement.text ") " ++ go no]).map
        (plain uses) = guardLines a tests no := by
  subst words
  cases tests <;> simp [guardLines]

theorem write_source (uses : Vive.C.Statement.Targets) (view : String)
    (i : Index) (l : ByteLayout) (value : String) (fits : Bool) (yes no : Nat) :
    Source {view, pos := i.expression, value} .store false yes no
      (plain uses (Native.ByteAccess.write view i l value fits yes no)) (writePlan i l fits) := by
  let a : Names := {view, pos := i.expression, value}
  unfold Native.ByteAccess.write
  dsimp only [Id.run,bind,pure,Id.instMonad]
  by_cases direct_ : (l == .u8)
  · simp only [direct_,ite_true,writePlan,Source]
    exact inline_op a .store _ _ (write_positive a i.bounds fits)
  simp only [direct_,Bool.false_eq_true,ite_false,writePlan]
  split
  · rename_i text found
    change extentText a l i.original = some text at found
    rw [negative] at found
    obtain ⟨test,hit,rfl⟩ := Option.map_eq_some.mp found
    rw [hit]
    refine ⟨_,ByteIO.parse_write ..,?_⟩
    rw [Renderer.Statement.join]
    simp only [entry,exit,List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
      Renderer.Statement.text,Renderer.Statement.text_append,branch,pointer,beq_self_eq_true,ite_true,
      Bool.false_eq_true,ite_false,List.map_id',List.cons_append,List.nil_append]
    congr 6
    apply check_lines
    rw [List.map_append]
    congr 1
    · cases i.bounds <;> rfl
    · cases fits <;> by_cases wide : l.bytes = 8 <;> simp [size,Native.oversizedElement,wide,Test.code]
  · rename_i absent
    change ∀ val, extentText a l i.original = some val → False at absent
    rw [negative] at absent
    cases got : short l i.original with
    | none => exact branch ..
    | some test => exact (absent _ (by rw [got]; rfl)).elim

end ViveProofs.Renderer.ByteAccess
