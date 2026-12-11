-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Heads

/-! Discovery equates arithmetic operands and their result. A comparison
    ties its two operands to one another and fixes the result to Bool.
    A shift preserves the left type and leaves the count independent.
    Operator admissibility is checked later in the ordinary solver. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

def shared (p : Var × Snapshot old) (arg : Expr) :=
  (p.1, (probe arg (some p.1) false p.2).2)

def separate (p : Var × Snapshot old) (arg : Expr) := (p.1, (probe arg none false p.2).2)

theorem Reads.shared {q : Snapshot old} (h : Reads q pair rule) (ins : Inputs lang keys q)
    (gen : Generates lang keys x) :
    Reads q (Discovery.shared pair x) (fun σ t => rule σ t ∧ wanted lang q x σ t) := by
  obtain ⟨arg, loc⟩ := gen.expected (ins.after h.grows h.locals) h.allocated false
  have same : wanted lang pair.2 x = wanted lang q x := by unfold wanted; rw [named_eq h.locals]
  rw [same] at arg
  have next := arg.read loc h.allocated
  have both := h.then (next := fun σ t u => wanted lang q x σ t ∧ t = u) next (by
    intro σ τ agree
    dsimp only
    rw [ins.wanted x _ _ agree])
  exact both.congr (by simp)

theorem Generates.free {q : Snapshot old} (gen : Generates lang keys x) (ins : Inputs lang keys q) :
    Reads q (probe x none false q) (wanted lang q x) :=
  (gen q ins none (by simp [Allocated]) false).congr (by simp [Matches])

theorem Reads.separate {q : Snapshot old} (h : Reads q pair rule) (ins : Inputs lang keys q)
    (gen : Generates lang keys x) :
    Reads q (Discovery.separate pair x) (fun σ t => rule σ t ∧ ∃ u, wanted lang q x σ u) := by
  have arg := gen.free (ins.after h.grows h.locals)
  have same : wanted lang pair.2 x = wanted lang q x := by unfold wanted; rw [named_eq h.locals]
  rw [same] at arg
  exact h.follow arg.discard arg.locals (by
    intro σ τ agree
    dsimp only
    rw [ins.wanted x _ _ agree])

theorem value_unary : Value hs names (.unary op x) t ↔ Value hs names x t ∧ (op.text = "!" → t = boolTy) := by
  constructor
  · intro h; cases h with | unary sub ok => exact ⟨sub, ok⟩
  · exact fun ⟨sub, ok⟩ => .unary sub ok

theorem value_binary : Value hs names (.binary op x y) t ↔
    ∃ a b, Value hs names x a ∧ Value hs names y b ∧ (kind op.text).agrees a b t := by
  constructor
  · intro h; cases h with | binary lhs rhs ok => exact ⟨_, _, lhs, rhs, ok⟩
  · exact fun ⟨_, _, lhs, rhs, ok⟩ => .binary lhs rhs ok

theorem generates_unary (gen : Generates lang keys x) : Generates lang keys (.unary op x) := by
  intro old q ins expected slot defer
  rw [probe.eq_7]
  simp only [beq_iff_eq]
  split
  · rename_i yes
    have start := allocate_reads ins.bounded (some boolTy)
    have out := (start.shared ins gen).attach slot
    exact out.congr (by simp [FromAnchor, wanted, value_unary, yes, and_comm])
  · rename_i no
    exact (gen q ins expected slot false).congr (by simp [wanted, value_unary, no])

def operation (tag : BinaryKind) (x y : Expr) (expected : Option Var) (q : Snapshot old) :=
  match tag with
  | .logic =>
    let args := shared (shared (allocate (some boolTy) q) x) y
    attach args.1 expected args.2
  | .comparison => fixed boolTy expected (shared (probe x none false q) y).2
  | .shift => separate (probe x expected false q) y
  | .uniform => shared (probe x expected false q) y

theorem probe_binary (q : Snapshot old) (op : Token) (x y : Expr) (expected : Option Var) (defer : Bool) :
    probe (.binary op x y) expected defer q = operation (kind op.text) x y expected q := by
  rw [probe.eq_8]
  unfold kind
  split
  · rfl
  split
  · rfl
  have shifts : (IntegerOp.shift? op.text).isSome = ["<<",">>","<<%",">>%"].contains op.text := by
    unfold IntegerOp.shift?
    split <;> simp_all
  simp only [state_bind, shifts]
  split <;> rfl

theorem generates_binary (lhs : Generates lang keys x) (rhs : Generates lang keys y) :
    Generates lang keys (.binary op x y) := by
  intro old q ins expected slot defer
  rw [probe_binary]
  cases tag : kind op.text with
  | logic =>
    have start := allocate_reads ins.bounded (some boolTy)
    have out := ((start.shared ins lhs).shared ins rhs).attach slot
    exact out.congr (by
      intro σ t
      simp only [wanted, value_binary, tag, BinaryKind.agrees, FromAnchor]
      constructor
      · rintro ⟨⟨⟨eq, a⟩, b⟩, context⟩
        exact ⟨⟨t, t, a, b, eq _ rfl, eq _ rfl, eq _ rfl⟩, context⟩
      · rintro ⟨⟨a, b, x, y, rfl, rfl, rfl⟩, ctx⟩
        exact ⟨⟨⟨by simp, x⟩, y⟩, ctx⟩)
  | comparison =>
    have args := (lhs.free ins).shared ins rhs
    exact (args.discard.finish args.locals slot boolTy).congr (by
      intro σ t
      simp only [wanted, value_binary, tag, BinaryKind.agrees]
      constructor
      · rintro ⟨⟨⟨u, a, b⟩, eq⟩, context⟩
        exact ⟨⟨u, u, a, b, rfl, eq⟩, context⟩
      · rintro ⟨⟨a, _, x, y, rfl, eq⟩, ctx⟩
        exact ⟨⟨⟨a, x, y⟩, eq⟩, ctx⟩)
  | shift =>
    have args := (lhs q ins expected slot false).separate ins rhs
    exact args.congr (by
      intro σ t
      simp only [wanted, value_binary, tag, BinaryKind.agrees]
      constructor
      · rintro ⟨⟨x, ctx⟩, b, y⟩
        exact ⟨⟨t, b, x, y, rfl⟩, ctx⟩
      · rintro ⟨⟨a, b, x, y, rfl⟩, ctx⟩
        exact ⟨⟨x, ctx⟩, b, y⟩)
  | uniform =>
    have args := (lhs q ins expected slot false).shared ins rhs
    exact args.congr (by
      intro σ t
      simp only [wanted, value_binary, tag, BinaryKind.agrees]
      constructor
      · rintro ⟨⟨x, ctx⟩, y⟩
        exact ⟨⟨t, t, x, y, rfl, rfl⟩, ctx⟩
      · rintro ⟨⟨a, b, x, y, rfl, rfl⟩, ctx⟩
        exact ⟨⟨x, ctx⟩, y⟩)

end ViveProofs.Inference.Discovery
