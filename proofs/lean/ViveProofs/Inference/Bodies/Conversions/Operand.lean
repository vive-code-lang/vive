-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Suggest

/-! The numeric equation and the target annotation
    follow the operand's optional default. The reader
    gives the result a fresh cell of the target type. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

def annotate (op : Token) (a : Expr) (t : Ty) (v : Var) : Solve Var := do
  require (.numeric a.site v)
  note op.toSite (← fresh (some t)) (some (.convert t))

def annotated (a : Expr) (t : Ty) (path : String) : Rule Ty Ty :=
  fun input out ds => out = t ∧ ds = [numericUse path a input]

theorem annotation (ready : Ready q) (n : v < q.store.size) (ok : Ordinary q.env t) :
    Defines variableRead q (fun σ => σ v) (annotated a t q.path) (annotate op a t v q) := by
  have h := requirement_defines (kind := .numeric) (site := a.site) (ctx := fun σ => σ v) ready n id (fun _ => rfl)
  let next := fun _ : Unit => fresh (some t) >>= fun i => note op.toSite i (some (.convert t))
  have r := Defines.bind (next := next) (right := variableRead) (after := Rule.anchor (some t))
    (variableRead.captures n) h (fun _ z _ entry => by
      have allowed : Ordinary z.env t := entry.state.same.env.symm ▸ ok
      exact (fresh_defines entry.state.ready (by simpa using allowed)).note _ _)
  exact r.congr (by simp [Rule.then,Rule.emit,Rule.anchor,annotated,numericUse,variableRead,eq_comm,and_assoc])

def converted (op : Token) (a : Expr) (ty : Ty) (v : Var) : Solve Var := do
  let source ← typeOf v
  if source == some .text then atSite a.site "S_UNSUPPORTED" "a host text path requires a direct text equality comparison"
  if source.any (· matches .view _) then atSite a.site "S_VIEW" "an incoming view is available only as a view call argument"
  if source.isNone then modify (offer op.toSite v ty)
  unless source == some .rawWord do require (.numeric a.site v)
  return ← note op.toSite (← fresh (some ty)) (some (.convert ty))

theorem converted_run (ready : Ready q) : converted op a ty v q =
    (propose op.toSite v ty >>= fun _ => annotate op a ty v) q := by
  unfold converted propose
  obtain ⟨src,z,h,_,_,good⟩ := typeOf_stable ready v
  simp only [annotate,discard_then,bind_assoc,bind_pure]
  dsimp only [Bind.bind,EStateM.bind]
  simp only [h]
  cases src with
  | none => simp; rfl
  | some t =>
    obtain ⟨⟨name,rfl⟩,_⟩ := good _ rfl
    simp; rfl

theorem convert_operand (ready : Ready q) (n : v < q.store.size) (ok : Ordinary q.env t) :
    Describes variableRead q (fun σ => σ v) (number a t q.path) (converted op a t v q) := by
  rw [converted_run ready]
  have h := proposal (s := op.toSite) (t := t) ready n
  let next := fun _ : Unit => annotate op a t v
  let after : Rule (Ty × Unit) Ty := fun g => annotated a t q.path g.1
  have r := Describes.follow (next := next) (right := variableRead) (after := after)
    (variableRead.captures n) h (fun _ z _ _ entry => by
      have allowed : Ordinary z.env t := entry.move.env.symm ▸ ok
      have val := annotation (op := op) (a := a) entry.move.ready (Nat.lt_of_lt_of_le n entry.move.size) allowed
      rw [entry.move.path] at val
      exact val.congr fun _ _ _ => Iff.rfl)
  exact r.congr (by simp [follow,after,annotated,requested,number,variableRead,and_assoc,and_left_comm])

end ViveProofs.Inference.Bodies.Conversions
