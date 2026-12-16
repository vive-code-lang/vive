-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Body.Statement

/-! A physical command with its own operand list emits exactly
    one row. Labels are stripped at the surrounding line boundary. -/
namespace ViveProofs.CoreSyntax.StorageOp.Original
open Vive.Core
open Vive.Frontend.Body (appendInstruction appendStatement)

def expansions := ["dispatch","taildispatch","match","call","call.isolated","split.call","ranges.call","edit.call","window.call","parallel","fork","tail","tabulate","locals","unwind","fault","type.size","type.align","type.all_bits_valid",
  "type.bit_width","type.bit_mask","type.msb_mask","type.is_signed",
  "type.fraction_bits","type.exponent_bits","type.exponent_bias"]

def Literal (ws : List String) :=
  ws ≠ [] ∧ ws.headD "" ∉ expansions ∧ (ws.headD "").startsWith "call.permit[" = false ∧
    (ws.headD "" = "return" → ws.length ≤ 2)

private theorem instruction (no : Literal ln.words) :
    appendInstruction resolve p ln = .ok {p with body := p.body.push ln} := by
  unfold appendInstruction
  generalize ln.words = ws at *
  split
  case h_6 =>
    simp only [pure_bind]
    split
    · split
      · rename_i active
        obtain ⟨q,known⟩ := Option.isSome_iff_exists.mp active
        rw [Vive.Source.LayoutQuery.fromOp?_iff.mp known] at no
        cases q <;> simp [Literal,expansions,Vive.Source.LayoutQuery.op] at no
      · rfl
    · rfl
  all_goals simp [Literal,expansions] at no

theorem pushed (no : Literal ln.words) (ok : appendStatement resolve rs p ln = .ok q) :
    q.body = p.body.push ln ∧ q.priorityFields? = p.priorityFields? := by
  have yes := instruction (resolve := resolve) (p := p) no
  unfold appendStatement at ok
  simp only [pure_bind,bind_pure] at ok
  generalize ln.words = ws at no ok
  split at ok
  case h_1 | h_2 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 =>
    have h := no.2.1
    simp only [List.headD_cons] at h
    exact (h (by decide)).elim
  case h_3 =>
    have b := no.2.2.2 rfl
    simp only [List.length_cons] at b
    omega
  case h_11 => exact (no.1 rfl).elim
  have pre := no.2.2.1
  simp only [List.headD_cons] at pre
  split at ok
  · rename_i on
    exact Bool.noConfusion (pre.symm.trans on)
  split at ok
  · cases ok
  change appendInstruction resolve p ln = .ok q at ok
  cases Except.ok.inj (ok.symm.trans yes)
  exact ⟨rfl,rfl⟩

end ViveProofs.CoreSyntax.StorageOp.Original
