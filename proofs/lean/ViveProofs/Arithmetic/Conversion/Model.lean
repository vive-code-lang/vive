-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallFrame
import Vive.Compiler.Correspondence.Conversion.Actions
import Vive.Core.ReferenceFacts
import Vive.Core.Reference.FrameOccupancy.Composition.Contract
import ViveProofs.Arithmetic.Floating.Instruction

/-!
# Realizing symbolic conversion operands in a physical frame

Each expression in the symbolic table denotes the value in the
corresponding slot when evaluated at the original argument bits.
A typed argument tuple establishes this relation at entry, and a
matched write preserves it. The word and floating accessors produce
the exact Reference values, including the low 32 bits on a narrow
raw export.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open FrameOccupancy.Composition (Inputs Shaped layout)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Floating (word_exact)

variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots args : Slots} {i : Nat} {q : CheckedProc}

abbrev Relation := Expression → Option Value → Prop

abbrev fixed (vars : Vive.Compiler.Correspondence.Lexical.Inputs) : Relation :=
  fun t slot => slot = some (t.eval vars)

structure Model (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (tbl : Table) (slots : Slots)
    (relation : Relation := fun t slot => slot = some (t.eval vars)) : Prop where
  size : tbl.size = slots.size
  value : ∀ i t, tbl.get i = some t → relation t slots[i]?.join

private theorem initial_value (hit : args[i]?.join = some v) (typed : Shaped rs (layout rs ty) v)
    (input : Expression.input i ty = some t) : t.eval (inputs args) = v := by
  cases ty <;> try contradiction
  case integer d =>
    by_cases oct : d.storage == .octet <;> simp [Expression.input,layout,FrameOccupancy.Composition.Layout.integer,oct] at input typed
    all_goals cases typed; cases input; simp only [Expression.eval,inputs,Term.eval,hit] <;> simp
  all_goals cases typed; cases input; simp only [Expression.eval, inputs, FloatTerm.eval, Term.eval, hit, word_exact, BitVec.ofNat_toNat] <;> simp

theorem input_expr (got : (initial q).get i = some t) :
    ∃ a, q.decl.args[i]? = some a ∧ a.live ∧ Expression.input i a.ty = some t := by
  unfold Table.get at got
  have inside := (Array.getElem?_eq_some_iff.mp (Option.join_eq_some.mp got)).1
  rw [getElem?_pos (initial q) i inside] at got
  simp only [initial, Array.getElem_ofFn] at got
  change (q.decl.args[i]?.bind (fun s => (guard s.live : Option Unit).bind fun _ => Expression.input i s.ty)) = some t at got
  simp only [Option.bind_eq_some] at got
  obtain ⟨a, seen, _, live, ty⟩ := got
  have present : a.live := by cases h : a.live <;> simp [guard, h] at live ⊢
  exact ⟨a,seen,present,ty⟩

theorem enter (supplied : Inputs rs q.decl args) : Model (inputs args) (initial q) (entrySlots q args) := by
  refine ⟨by simp [initial, Proc.slots, entrySlots, supplied.arity], fun i t got => ?_⟩
  obtain ⟨_, seen, present, ty⟩ := input_expr got
  obtain ⟨v, hit, typed⟩ := supplied.stored _ _ seen present
  rw [CallInventory.value_eq_join] at hit
  have arg : i < args.size := supplied.arity.symm ▸ (List.getElem?_eq_some_iff.mp seen).1
  rw [entrySlots_arg arg, hit, initial_value hit typed ty]

theorem Model.replace (model : Model vars tbl slots relation) (i : Nat) (expr : Option Expression) (v : Option Value)
    (ok : ∀ t, expr = some t → relation t v) : Model vars (tbl.set! i expr) (slots.set! i v) relation := by
  refine ⟨by simp [model.size], fun j x hit => ?_⟩
  unfold Table.get at hit
  by_cases same : i = j
  · subst j
    have bound := (Array.getElem?_eq_some_iff.mp (Option.join_eq_some.mp hit)).1
    simp at bound
    simp [Array.set!_eq_setIfInBounds, bound] at hit
    simpa [Array.set!_eq_setIfInBounds, ← model.size, bound] using ok x hit
  · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne same] at hit ⊢
    exact model.value j x hit

theorem Model.install (model : Model vars tbl slots relation) (i : Nat) (valid : relation t (some v)) :
    Model vars (tbl.set! i (some t)) (slots.set! i (some v)) relation :=
  model.replace _ _ _ (fun _ same => Option.some.inj same ▸ valid)

theorem Model.put (model : Model vars tbl slots) (i : Nat) (t : Expression) :
    Model vars (tbl.set! i (some t)) (slots.set! i (some (t.eval vars))) := model.install i rfl

theorem Model.live (model : Model vars tbl slots) (term : tbl.get i = some t) :
    liveAt slots i = .ok (t.eval vars) := by simp only [liveAt, model.value i t term, pure, Except.pure]

abbrev OctetReads (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (tbl : Table) (slots : Slots) :=
  ∀ {i t}, tbl.get i = some (.octet t) → slots[i]?.join = some (.octet (t.eval vars).toUInt8)

theorem Model.octets (model : Model vars tbl slots) : OctetReads vars tbl slots := fun h => model.value _ _ h

abbrev WordReads (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (tbl : Table) (slots : Slots) :=
  ∀ {a t}, tbl.word? a = some t → readArg slots a = .ok (t.eval vars)

theorem Model.word_of (model : Model vars tbl slots relation)
    (known : ∀ t v, relation (.word t) v → fixed vars (.word t) v) (term : tbl.word? a = some t) :
    readArg slots a = .ok (t.eval vars) := by
  cases a with
  | lit => cases term; rfl
  | reg i =>
    simp only [Table.word?] at term
    split at term <;> try contradiction
    rename_i x hit
    cases term
    have h := known _ _ (model.value _ _ hit)
    unfold fixed at h
    simp only [readArg, liveAt, h, Expression.eval, bind, Except.bind, pure, Except.pure]

theorem Model.word (model : Model vars tbl slots) (term : tbl.word? a = some t) :
    readArg slots a = .ok (t.eval vars) := model.word_of (fun _ _ ok => ok) term

theorem Model.float (model : Model vars tbl slots) (term : tbl.float? p i = some t) :
    readFloat slots p i = .ok (t.eval vars p) := by
  unfold Table.float? at term
  split at term <;> try contradiction
  rename_i q x hit
  split at term <;> try contradiction
  subst q
  cases term
  simp [readFloat, model.live hit, Expression.eval, bind, Except.bind, pure, Except.pure]

theorem bits_value (p : Precision) (x : FloatTerm) :
    (Expression.bits p x).eval vars = .word (x.eval vars p).toNat.toUInt64 := by
  cases x <;> try rfl
  case pattern x =>
    cases p with
    | binary64 =>
      change Value.word (x.eval vars) = .word ((x.eval vars).toNat % 2^64).toUInt64
      simp [Nat.mod_eq_of_lt (x.eval vars).toNat_lt]
    | binary32 =>
      change Value.word ((x.eval vars) &&& 0xffffffff) = .word ((x.eval vars).toNat % 2^32).toUInt64
      apply congrArg Value.word
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      change _ = ((x.eval vars).toNat % 2^32) % 2^64
      omega

abbrev PatternReads (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (tbl : Table) (slots : Slots) :=
  ∀ {p i t bits}, tbl.float? p i = some t → Expression.bits p t = .word bits →
    ∃ raw, readFloat slots p i = .ok raw ∧ bits.eval vars = raw.toNat.toUInt64

theorem Model.patterns (model : Model vars tbl slots) : PatternReads vars tbl slots := by
  intro p i t bits got source
  have eq := bits_value (vars:=vars) p t
  rw [source] at eq
  exact ⟨_,model.float got,Value.word.inj eq⟩

end ViveProofs.Arithmetic.Conversion
