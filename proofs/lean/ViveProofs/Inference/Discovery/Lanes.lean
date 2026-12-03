-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Heads

/-! A packed lane operation shares one nominal type between its
    operands and its result. These are the discovery equations.
    The ordinary checker requires a full word and a legal literal width. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Vive.Core.IR (LaneOp)
open Traversal (sequence)

theorem Contract.of_lanes (h : Contract lang σ name inputs result) (head : Calls.Named lang.calls name .unknown)
    (op : LaneOp.parse? name.text = some lane) : inputs = List.replicate (arity lane) result := by
  cases h with
  | procedure found => cases named_unique found head
  | template found _ => cases named_unique found head
  | conversion found _ => cases named_unique found head
  | record found => cases named_unique found head
  | lanes _ parsed _ => cases Option.some.inj (parsed.symm.trans op); rfl

theorem value_lanes (head : Calls.Named lang.calls name .unknown) (op : LaneOp.parse? name.text = some lane)
    (size : args.size = arity lane) :
    Value (Contract lang σ) names (.call name args) ty ↔
      Each (Value (Contract lang σ) names) args.toList (List.replicate args.size ty) := by
  rw [size]
  constructor
  · intro val
    cases val with
    | call sig _ sub => cases sig.of_lanes head op; exact sub
  · intro sub
    exact .call (.lanes head op ty) (by simp [size]) sub

private def operand (a : Expr) (i : Var) : Discover old Unit := discard (probe a (some i))

private theorem operands (i : Var) (xs : List Expr) :
    sequence (fun a => @operand old a i) xs =
      sequence (fun p => operand p.1 p.2) (xs.zip (List.replicate xs.length i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, sequence, ih]

private theorem perform_lanes (op : LaneOp.parse? name.text = some lane) (q : Snapshot old) :
    let mark := attach (allocate none q).1 expected (allocate none q).2
    perform name env .unknown args expected q =
      (mark.1, (sequence (fun a => operand a mark.1) args.toList mark.2).2) := by
  simp only [perform, op, Option.isSome_some, ↓reduceIte]
  rw [← Traversal.forIn_sequence]
  rfl

private theorem plan_operand (bound : i < n) : Plan lang keys n (@operand old) (fun i σ => σ i) i :=
  ⟨fun _ _ same => same _ bound, fun _ gen _ ins large => gen.expected ins (Nat.lt_of_lt_of_le bound large) false⟩

theorem handles_lanes (head : Calls.Named lang.calls name .unknown) (op : LaneOp.parse? name.text = some lane)
    (size : args.size = arity lane) (children : ∀ a ∈ args, Generates lang keys a) :
    Handles lang keys .unknown name args := by
  intro old q ins expected slot
  rw [perform_lanes op, operands]
  let mark := attach (allocate none q).1 expected (allocate none q).2
  have pos := (allocate_reads ins.bounded none).attach slot
  let ys := List.replicate args.toList.length mark.1
  have plan (i : Var) (mem : i ∈ ys) : Plan lang keys (width mark.2) (@operand old) (fun i σ => σ i) i := by
    have eq : i = mark.1 := (List.mem_replicate.mp mem).2
    exact plan_operand (eq ▸ pos.allocated)
  obtain ⟨arg, kept⟩ := sequence_establishes (xs := args.toList) (ys := ys)
    (ins.after pos.grows pos.locals) (by simpa using children) plan
  rw [Arguments.same pos.locals] at arg
  have rest := arg.read kept pos.allocated
  have items (σ : Assignment) : Arguments lang q (fun i σ => σ i) args.toList ys σ ↔
      wanted lang q (.call name args) σ (σ mark.1) := by
    unfold Arguments wanted
    rw [value_lanes head op size, ← each_map (Value (Contract lang σ) (named q σ)) args.toList ys σ]
    simp [ys]
  have tail := rest.congr (r := fun σ t => wanted lang q (.call name args) σ (σ mark.1) ∧ σ mark.1 = t) (by
    intro σ t
    rw [items])
  have both := pos.then (next := fun σ x y => wanted lang q (.call name args) σ x ∧ x = y) tail (by
    intro σ τ same
    dsimp only
    rw [ins.wanted _ _ _ same])
  exact both.congr (by
    intro σ t
    constructor
    · rintro ⟨_, ⟨_, ctx⟩, inputs, rfl⟩
      exact ⟨inputs, ctx⟩
    · exact fun ⟨inputs, ctx⟩ => ⟨t, ⟨by simp [FromAnchor], ctx⟩, inputs, rfl⟩)

end ViveProofs.Inference.Discovery
