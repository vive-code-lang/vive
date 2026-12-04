-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Syntax
import ViveProofs.Inference.Bodies.Occurrences.Flow
import ViveProofs.Inference.Bodies.Term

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

def Display (q z : Problem) (σ : Assignment) (e : Expr) (v : Var) :=
  ∃ p, Value (table q σ) e (σ v) p ∧ Wrote q z σ p

def Paints (q z : Problem) (e : Expr) (v : Var) := ∀ σ, Model z.store σ → Display q z σ e v

def Core (allowed : Token → Prop) (e : Expr) :=
  ∀ {q : Problem} {input : Option Var} {v z}, Context allowed q → Slot q input → Parser.Reads (expressionCore e input) q v z → Paints q z e v

structure Passage (q z : Problem) (e : Expr) (i : Option Var) (v : Var) : Prop where
  growth : ∃ cs, Change q z cs
  slot : v < z.store.size
  target : ∀ σ, Model z.store σ → Matches i v σ
  paints : Paints q z e v

def Reader (allowed : Token → Prop) (e : Expr) :=
  ∀ {q : Problem} {i v z}, Context allowed q → Slot q i → Parser.Reads (expression e i) q v z → Passage q z e i v

theorem packaging (form : Term allowed e) (ctx : Context allowed q) (slot : Slot q i)
    (hit : Parser.Reads (expression e i) q v z) (h : Paints q z e v) : Passage q z e i v := by
  unfold Parser.Reads at hit
  cases i with
  | none =>
    have p := form.read.value q ctx
    rw [hit] at p
    obtain ⟨_,p⟩ := p
    exact ⟨⟨_,p.state⟩,p.result,by simp [Matches],h⟩
  | some j =>
    have p := form.read.expected q j ctx (slot j rfl)
    rw [hit] at p
    obtain ⟨_,p⟩ := p
    exact ⟨⟨_,p.state⟩,p.result,fun σ m _ eq => Option.some.inj eq ▸ (p.sound σ m).2,h⟩

theorem Reader.free (h : Reader allowed e) (ctx : Context allowed q) (ok : Parser.Reads (expression e) q v z) :
    Passage q z e none v := h ctx (by simp [Slot]) ok

theorem Reader.given (h : Reader allowed e) (ctx : Context allowed q) (bound : i < q.store.size)
    (ok : Parser.Reads (expression e (some i)) q v z) : Passage q z e (some i) v := h ctx (by simpa [Slot]) ok

theorem Passage.next (h : Passage q z e i v) (ctx : Context allowed q) : Context allowed z :=
  let ⟨_,grow⟩ := h.growth; ctx.after grow

theorem Passage.table (h : Passage q z e i v) : Occurrences.table z = Occurrences.table q :=
  let ⟨_,grow⟩ := h.growth; table_eq grow.same.signatures

theorem Passage.retain (h : Passage q z e i v) (m : Model z.store σ) : Model q.store σ :=
  let ⟨_,grow⟩ := h.growth; grow.preserves σ m

theorem Passage.bound (h : Passage q z e i v) (m : j < q.store.size) : j < z.store.size :=
  let ⟨_,grow⟩ := h.growth; Nat.lt_of_lt_of_le m grow.size

theorem Passage.expected (h : Passage q z e (some i) v) (m : Model z.store σ) : σ v = σ i := h.target σ m i rfl

end ViveProofs.Inference.Bodies.Occurrences
