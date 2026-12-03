-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Permitted

/-!
# Public typed IEEE formulas under the runtime profile

A typed operand tuple supplies its raw patterns in declaration
order. With the reference primitives the possible public return
is precisely the unique result of the mathematical expression.
For an admitted numerical host, the checked budget suffices for
publication of a value satisfying the permitted rule at every
nested arithmetic step. The register check precedes execution.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion (Verified inputs FloatTerm Tree Schema)
open Arithmetic.Conversion.Permitted (Allows Outcome)
open Arithmetic.Floating (Calculates Root)
open Native.FloatingC.Export (Runtime)
open Renderer.Floating.Group (Required)
variable {c : Artifact source name product} {n : Nat} {schema : Schema n}

open Renderer.Floating (canonical)
variable {p : Precision} {expr : FloatTerm}

abbrev directForm := Vive.Compiler.Correspondence.Conversion.Floating.direct

def floats (ws : List (Raw p)) := ws.map (Datum.fp p)

def patterns (ws : List (Raw p)) := operands (ws.map (·.toNat.toUInt64))

theorem inputs_floats (ws : List (Raw p)) : inputs (slots (floats ws)) = patterns ws := by
  funext i
  simp only [inputs, slot_join, floats, patterns, operands, List.getElem?_map]
  cases ws[i]? <;> rfl

theorem floats_legal (form : Verified source c.original (directForm p n expr)) (ws : List (Raw p)) (size : ws.length = n) :
    Legal c (floats ws) := by
  apply typed form
  change (floats ws).map Datum.ty = List.replicate n (.fp p)
  rw [← size]
  simp [floats, Datum.ty, List.map_map, Function.comp_def]
  exact List.map_const

theorem expects_floats (ws : List (Raw p)) :
    Expected (directForm p n expr) (floats ws) v ↔
      ∃ raw, Calculates Root.permitted (patterns ws) p expr raw ∧ v = some (.fp p raw) := by
  unfold Expected
  rw [inputs_floats]
  constructor
  · intro h
    obtain ⟨_,eq,val⟩ := Allows.float h
    exact ⟨_,val,payload eq⟩
  · rintro ⟨_, val, rfl⟩
    exact .fp val

theorem direct_value (form : Verified source c.original (directForm p n expr)) (ws : List (Raw p)) (size : ws.length = n) :
    Finished source c.original policy mem c.call.arity (floats ws) (some (.fp p (expr.eval (patterns ws) p))) := by
  apply formula form (floats_legal form ws size)
  rw [inputs_floats]
  rfl

theorem direct_iff (form : Verified source c.original (directForm p n expr)) (ws : List (Raw p)) (size : ws.length = n)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) :
    (∃ fuel, run c.call ctrl canonical (floats ws) dst caller fuel = .returned status out) ↔
      status = true ∧ ∃ raw, Calculates Root.bits (patterns ws) p expr raw ∧ out = publish caller dst (some (.fp p raw)) := by
  have h := reference_iff (policy := {}) (mem := {}) (floats_legal form ws size) admit ready
  exact (known_iff h (direct_value form ws size)).trans (prescribed (.fp p) (fun _ => Arithmetic.Floating.formula_iff))

theorem runtime_direct (form : Verified source c.original (directForm p n expr)) (rt : Runtime c.call profile ieee envText)
    (ws : List (Raw p)) (size : ws.length = n) (ready : Ready c.call dst caller) (stable : c.stable)
    (target : Required rt.arithmetic.worker.header.library c.call.image platform)
    (forward : c.call.image.Forward) (enough : c.call.image.budget ≤ fuel) :
    if Enabled c profile regs then
      ∃ raw, Calculates Root.permitted (patterns ws) p expr raw ∧
        invoke c rt regs order platform (floats ws) dst caller fuel = reports caller dst (some (.fp p raw))
    else invoke c rt regs order platform (floats ws) dst caller fuel = .returned false caller := by
  have h := runtime_formula (regs := regs) (order := order) form rt (floats_legal form ws size) ready stable target forward enough
  split
  · rw [if_pos (by assumption)] at h
    obtain ⟨v, result, done⟩ := h
    obtain ⟨bits, value, rfl⟩ := (expects_floats _).mp result
    exact ⟨bits, value, done⟩
  · exact disabled (by assumption)

theorem public_direct (form : Verified source c.original (directForm p n expr)) (ws : List (Raw p)) (size : ws.length = n)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) (stable : c.stable)
    (target : Renderer.Floating.Group.Requires c.call.image platform)
    (done : run c.call ctrl platform (floats ws) dst caller fuel = .returned status out) :
    status = true ∧ ∃ raw, Calculates Root.permitted (patterns ws) p expr raw ∧
      out = publish caller dst (some (.fp p raw)) := by
  obtain ⟨v,⟨ok, pub⟩, result⟩ := public_formula form (floats_legal form ws size) admit ready stable target done
  obtain ⟨raw,value,rfl⟩ := (expects_floats _).mp result
  exact ⟨ok,raw,value,pub⟩

theorem source_direct (form : Verified source c.original (directForm p n expr)) (ws : List (Raw p)) (size : ws.length = n) :
    Permitted source c.original policy mem c.call.arity (floats ws) answer ↔
      ∃ raw, Arithmetic.Floating.Options expr.variableNaN p (expr.eval (patterns ws) p) raw ∧
        answer = some (.fp p raw) := by
  rw [permitted_formula_iff form (floats_legal form ws size), expects_floats]
  simp only [Calculates.options]

end ViveProofs.Exports.Floating
