-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Origin

/-! A schema's exposure and named state records each come from
    a specific clause of the original declaration. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.Source (Line)
open Vive.FrameSyntax (Frame)

def Exposes (n : String) (ws : List String) := ∃ ns, ws = "expose" :: ns ∧ n ∈ ns

def StatesAs (state : String) (ns ws : List String) := ws = "state" :: state :: ns

def Mentions (rows : List Line) (rule : List String → Prop) := ∃ l ∈ rows, rule l.words

private theorem exposure (h : Clause f ws g) : n ∈ g.exposed ↔ n ∈ f.exposed ∨ Exposes n ws := by
  cases h <;> simp [Frame.addState,Exposes]

private theorem named_state (h : Clause f ws g) : (s,ns) ∈ g.states ↔ (s,ns) ∈ f.states ∨ StatesAs s ns ws := by
  cases h <;> dsimp only [Frame.addState] <;> simp [StatesAs,eq_comm,or_comm]

private theorem mentions (r : Line) (rest : List Line) :
    Mentions (r::rest) rule ↔ rule r.words ∨ Mentions rest rule := by simp [Mentions]

theorem Clauses.exposed (cs : Clauses f lines g) :
    n ∈ g.exposed ↔ n ∈ f.exposed ∨ Mentions lines (Exposes n) := by
  induction cs with
  | done => simp [Mentions]
  | more h _ ih => rw [ih,exposure h,mentions,or_assoc]

theorem Clauses.named (cs : Clauses f lines g) :
    (s,ns) ∈ g.states ↔ (s,ns) ∈ f.states ∨ Mentions lines (StatesAs s ns) := by
  induction cs with
  | done => simp [Mentions]
  | more h _ ih => rw [ih,named_state h,mentions,or_assoc]

theorem Declared.exposes (h : Declared path d f) : n ∈ f.exposed ↔ Mentions d.body.toList (Exposes n) := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,rfl⟩,cs,_⟩ := h
  simpa using cs.exposed

theorem Declared.named (h : Declared path d f) : (s,ns) ∈ f.states ↔ Mentions d.body.toList (StatesAs s ns) := by
  obtain ⟨_,_,_,_,⟨_,_,_,_,_,rfl⟩,cs,_⟩ := h
  simpa using cs.named

end ViveProofs.CoreSyntax.Schemas

