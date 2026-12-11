-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Operands
import ViveProofs.Inference.Origins.Path

/-! Every expression and place read in the production solver records a binding permitted at that syntax node. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)
open scoped ViveProofs.Effects.Generation

private theorem path_root {p : Host.Path} (h : Inside r bs p) : Checks r bs (lookup p.root) := lookup_at h.root

private theorem arguments (h : All r bs (.call callee args)) : ∀ a ∈ args, All r bs a := by
  intro a mem
  exact h.operand (Array.mem_toList.mpr mem)

private theorem path_index (p : {p // Host.SmallerIndices e p}) (inside : Inside r bs p.val)
    (member : Host.Step.index site pos ty ∈ p.val.steps)
    (ih : ∀ path, Host.SmallerIndices e path → ∀ s j ty, Host.Step.index s j ty ∈ path.steps →
      ∀ bs, All r bs j → Checks r bs (Elaboration.expression j)) : Checks r bs (Elaboration.expression pos) :=
  ih _ p.property _ _ _ member _ (inside.index _ _ _ member)

private theorem readers (r : Origin) :
    (∀ e ctx bs, All r bs e → Checks r bs (expression e ctx)) ∧
    (∀ e ctx bs, All r bs e → Checks r bs (expressionCore e ctx)) ∧
    (∀ keyword value arms expected bs, All r bs (.matchValue keyword value arms) → Checks r bs (matchExpr keyword value arms expected)) ∧
    (∀ e bs, All r bs e → Checks r bs (place e)) ∧
    (∀ env e bs, All r bs e → Checks r bs (plainPlace env e)) ∧
    (∀ t a b bs, All r bs (.binary t a b) → Checks r bs (binaryExpr t a b)) := by
  apply expression.mutual_induct
    (fun e ctx => ∀ bs, All r bs e → Checks r bs (expression e ctx))
    (fun e ctx => ∀ bs, All r bs e → Checks r bs (expressionCore e ctx))
    (fun keyword value arms expected => ∀ bs, All r bs (.matchValue keyword value arms) → Checks r bs (matchExpr keyword value arms expected))
    (fun e => ∀ bs, All r bs e → Checks r bs (place e))
    (fun env e => ∀ bs, All r bs e → Checks r bs (plainPlace env e))
    (fun t a b => ∀ bs, All r bs (.binary t a b) → Checks r bs (binaryExpr t a b))
  all_goals intros; rename_i bs cover
  all_goals first
    | unfold Elaboration.expression
    | unfold expressionCore
    | unfold matchExpr
    | unfold place
    | unfold plainPlace
    | unfold binaryExpr
  all_goals try simp only [*, Bool.false_eq_true, ↓reduceIte]
  all_goals
    repeat' first
      -- The host path read supplies evidence needed by the continuation.
      | with_reducible apply inspect cover
      | flow_control Relates.bind
      | with_reducible apply call_ok _ _ _ _ _ (arguments cover)
      | with_reducible apply index_ok
      | with_reducible apply window_ok
      | with_reducible apply branches_ok
      | origin_step
  all_goals first
    | exact arm_ok _ _ cover _ (by assumption)
    | exact lookup_at cover.name
    | (apply awaited; apply All.name; exact cover.operand (by simp [operands]))
    | (apply_assumption <;> first | assumption | exact cover.operand (by simp [operands, *]))
    | (apply path_root; assumption)
    | (apply path_index <;> assumption)

theorem reads {r : Origin} (h : All r bs e) (ctx) : Checks r bs (expression e ctx) := (readers r).1 e ctx bs h

theorem place_reads {r : Origin} (h : All r bs e) : Checks r bs (place e) := (readers r).2.2.2.1 e bs h

theorem capture_ok (h : All r bs e) : Checks r bs (hostCapture e) := by
  unfold hostCapture
  repeat' first | with_reducible apply inspect h | origin_step
  all_goals first | exact place_reads h | (apply path_root; assumption)

/-- The solver restores lexical visibility after an expression.
    Each new mapping is an edge in this particular source syntax. -/
theorem expression_source (input : visible q bs) (run : Reads (Elaboration.expression e ctx) q v z) :
    visible z bs ∧ ∀ k t, z.origins[k]? = some t → q.origins[k]? = some t ∨ Expression bs e k t := by
  let r : Origin := fun k t => q.origins[k]? = some t ∨ Expression bs e k t
  have h : All r bs e := fun _ _ edge => .inr edge
  have prior : Agrees r bs q := ⟨input,fun _ _ known => .inl known⟩
  have done := (reads h ctx).success run prior
  exact ⟨done.lookup,done.sources⟩

end ViveProofs.Inference.Origins
