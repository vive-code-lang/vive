-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Hidden

/-! Each ordinary argument records the inferred type
    demanded by its formal slot. Its constraint checks
    and its stored-value marker belong to this use. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open scoped Persistence

def Provided (plan : Conversions.Heads) (q z : Problem) (σ : Assignment) (a : Expr) (p : Var) :=
  ∃ x, Value (withDomains plan.target (table q σ)) a (σ p) x ∧ Wrote q z σ (x ++ save a)

private theorem accepts (expr : Reader plan a) (ctx : Conversions.Input plan q)
    (slot : i < q.store.size) (copy : Copyable q i)
    (ok : Parser.Reads (Calls.argument a i mode (expression a (some i)) other) q b z)
    (m : Model z.store σ) : Provided plan q z σ a i := by
  obtain ⟨req,u,hit,step,_,_⟩ := typeOf_stable ctx.ready i
  have opt : Bodies.Fits q.env req := Bodies.same_type hit ▸ copy.fits ctx.ready
  unfold Parser.Reads at ok
  rw [argument_value hit opt] at ok
  obtain ⟨_,v,pre,ok⟩ := (reads_bind ..).mp ok
  obtain ⟨_,w,read,store_⟩ := (reads_bind ..).mp ok
  have fits_ : Bodies.Fits u.env req := step.same.env.symm ▸ opt
  have valid := Bodies.precheck (a := a) (mode := mode) step.ready fits_
  unfold Parser.Reads at pre
  rw [pre] at valid
  obtain ⟨_,ready⟩ := valid
  have before := step.then ready.state
  have p := expr.given (ctx.after (Conversions.erased before)) (Nat.lt_of_lt_of_le slot before.size) read
  have fit := rewind store_ m
  obtain ⟨ls,h,r⟩ := p.paints σ fit
  rw [table_eq before.same.signatures,p.expected fit] at h
  have old := (precheck a req mode).success pre h r
  exact ⟨ls,h,((quiet hit σ).enter old).then (stored store_ σ)⟩

theorem passed (expr : Reader plan a) (ctx : Conversions.Input plan q) (slot : f.2.1 < q.store.size)
    (copy : Copyable q f.2.1) (ok : Parser.Reads (actual t roots a f) q b z)
    (m : Model z.store σ) : Provided plan q z σ a f.2.1 := by
  unfold actual at ok
  obtain ⟨_,_,val,end_⟩ := (reads_bind ..).mp ok
  obtain ⟨ls,p,r⟩ := accepts expr ctx slot copy val (rewind end_ m)
  exact ⟨ls,p,r.leave (quiet end_ σ)⟩

end ViveProofs.Inference.Bodies.Occurrences
