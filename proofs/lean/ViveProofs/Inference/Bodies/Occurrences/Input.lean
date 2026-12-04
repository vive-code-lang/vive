-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Syntax
import ViveProofs.Inference.Bodies.Occurrences.Flow
import ViveProofs.Inference.Bodies.Conversions.Term

/-! The occurrence reader extends the principal type
    reader with the annotations of one ground model.
    A supplied type context equals the resulting value
    in each model after a successful read. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

def table (q : Problem) (σ : Assignment) : Registry := (world q σ).procedures

theorem table_eq (h : z.signatures = q.signatures) : table z = table q := by
  funext σ
  simp only [table,world,h]

def Slot (q : Problem) (i : Option Var) := ∀ j, i = some j → j < q.store.size
def Matches (input : Option Var) (v : Var) (σ : Assignment) := ∀ j, input = some j → σ v = σ j

def Display (plan : Conversions.Heads) (q z : Problem) (σ : Assignment) (e : Expr) (v : Var) :=
  ∃ p, Value (withDomains plan.target (table q σ)) e (σ v) p ∧ Wrote q z σ p

def Paints (plan : Conversions.Heads) (q z : Problem) (e : Expr) (v : Var) := ∀ σ, Model z.store σ → Display plan q z σ e v

def Core (plan : Conversions.Heads) (e : Expr) :=
  ∀ {q : Problem} {input : Option Var} {v z}, Conversions.Input plan q → Slot q input → Parser.Reads (expressionCore e input) q v z → Paints plan q z e v

structure Passage (plan : Conversions.Heads) (q z : Problem) (e : Expr) (i : Option Var) (v : Var) : Prop where
  growth : ∃ cs, Conversions.Moves q z cs
  slot : v < z.store.size
  target : ∀ σ, Model z.store σ → Matches i v σ
  paints : Paints plan q z e v

def Reader (plan : Conversions.Heads) (e : Expr) :=
  ∀ {q : Problem} {i v z}, Conversions.Input plan q → Slot q i → Parser.Reads (expression e i) q v z → Passage plan q z e i v

theorem packaging (form : Term plan.allowed e) (ctx : Conversions.Input plan q) (slot : Slot q i)
    (hit : Parser.Reads (expression e i) q v z) (h : Paints plan q z e v) : Passage plan q z e i v := by
  unfold Parser.Reads at hit
  cases i with
  | none =>
    have p := (Conversions.reads form).free q ctx
    rw [hit] at p
    obtain ⟨_,_,p⟩ := p
    exact ⟨⟨_,p.move⟩,p.bound,by simp [Matches],h⟩
  | some j =>
    have p := (Conversions.reads form).checked q j ctx (slot j rfl)
    rw [hit] at p
    obtain ⟨_,_,p⟩ := p
    exact ⟨⟨_,p.move⟩,p.bound,fun σ m _ eq => Option.some.inj eq ▸ (p.sound m).2,h⟩

theorem Reader.free (h : Reader plan e) (ctx : Conversions.Input plan q) (ok : Parser.Reads (expression e) q v z) :
    Passage plan q z e none v := h ctx (by simp [Slot]) ok

theorem Reader.given (h : Reader plan e) (ctx : Conversions.Input plan q) (bound : i < q.store.size)
    (ok : Parser.Reads (expression e (some i)) q v z) : Passage plan q z e (some i) v := h ctx (by simpa [Slot]) ok

theorem Passage.next (h : Passage plan q z e i v) (ctx : Conversions.Input plan q) : Conversions.Input plan z :=
  let ⟨_,grow⟩ := h.growth; ctx.after grow

theorem Passage.table (h : Passage plan q z e i v) : Occurrences.table z = Occurrences.table q :=
  let ⟨_,grow⟩ := h.growth; table_eq grow.signatures

theorem Passage.retain (h : Passage plan q z e i v) (m : Model z.store σ) : Model q.store σ :=
  let ⟨_,grow⟩ := h.growth; grow.preserves σ m

theorem Passage.bound (h : Passage plan q z e i v) (m : j < q.store.size) : j < z.store.size :=
  let ⟨_,grow⟩ := h.growth; Nat.lt_of_lt_of_le m grow.size

theorem Passage.expected (h : Passage plan q z e (some i) v) (m : Model z.store σ) : σ v = σ i := h.target σ m i rfl

end ViveProofs.Inference.Bodies.Occurrences
