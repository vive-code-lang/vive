-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.Expected

/-! A local annotation seeds the initializer's type.
    The declaration stores its value and records its
    binding at the declaration token. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open scoped Persistence

theorem marked (form : Term plan.allowed e) (note_ : Blocks.OrdinaryNote q.env ann) (ctx : Conversions.Input plan q)
    (ok : Parser.Reads (Blocks.read ann e) q v z) : Paints plan q z e v := by
  cases ann with
  | none => exact (Reader.free (reader form) ctx ok).paints
  | some n =>
    have eq : Blocks.read (some n) e = annotated n >>= expectType e := by
      unfold Blocks.read expected? expectType
      simp [bind_assoc]
    rw [eq] at ok
    obtain ⟨_,_,first,read⟩ := (reads_bind ..).mp ok
    have ty := note_ _ rfl
    rcases Blocks.annotation ty with ⟨_,h⟩|⟨_,_,h⟩
    · obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj (h.symm.trans first)
      intro σ m
      obtain ⟨target,out⟩ := expected form ctx ty read m
      unfold Display
      rw [target]
      exact out
    · cases first.symm.trans h

private def recordBinding (n : Token) (e : Expr) (v : Var) : Solve Bool := do
  Elaboration.require (.bindable n.toSite v)
  Elaboration.bind n v
  Elaboration.stored e
  return false

private theorem method (n ann e lead) : Blocks.action (.bind n ann e) lead = Blocks.read ann e >>= recordBinding n e := by
  unfold recordBinding
  simp [Blocks.action,Elaboration.statement,Blocks.read,bind_assoc]

theorem binding (form : Term plan.allowed e) (note_ : Blocks.OrdinaryNote env ann) : One plan env (.bind n ann e) := by
  intro q lead y z ctx h ok σ m
  rw [method] at ok
  obtain ⟨v,_,value,last⟩ := (reads_bind ..).mp ok
  unfold recordBinding at last
  have read := marked form (h.symm ▸ note_) ctx.context value
  obtain ⟨_,head,w⟩ := read σ (rewind last m)
  obtain ⟨_,_,req,last⟩ := (reads_bind ..).mp last
  obtain ⟨_,_,b,last⟩ := (reads_bind ..).mp last
  obtain ⟨_,_,s,tail⟩ := (reads_bind ..).mp last
  cases tail
  exact ⟨_,.bind head,w.then (((require req σ).then (bind b σ)).then (stored s σ))⟩

end ViveProofs.Inference.Bodies.Occurrences.Statements
