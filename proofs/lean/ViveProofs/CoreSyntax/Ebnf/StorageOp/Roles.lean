-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Shapes

/-! Each named operand production derives precisely one physical
    word of its declared lexical category. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageOp
open CoreSyntax.StorageOp (Role Place Word Unsigned Path Member Extent Negative Layout widths laneWidths)
open Grammar (Rules Rule)
open Grammar.Rule (token ref)

def Single (g : Rules) (t : Rule) (p : String → Prop) := ∀ ws, Accepts g t ws ↔ ∃ w, ws = [w] ∧ p w

private theorem leaf (h : ∀ s, vocabulary.token k s ↔ p s) : Single g (token k) p := by
  intro ws; simp only [token_iff,h]

theorem Single.select (h : g.lookup k = some t) (within : Single g t p) : Single g (ref k) p :=
  fun _ => (reference h).trans (within _)

theorem Single.union (x : Single g a p) (y : Single g b q) : Single g (.alt a b) (fun w => p w ∨ q w) := by
  intro ws
  rw [choice,x ws,y ws]
  exact ⟨fun h => by rcases h with ⟨_,rfl,s⟩|⟨_,rfl,s⟩ <;> first | exact ⟨_,rfl,.inl s⟩ | exact ⟨_,rfl,.inr s⟩,
    fun ⟨w,e,h⟩ => h.imp (fun k => ⟨w,e,k⟩) (fun k => ⟨w,e,k⟩)⟩

open Single

theorem verbs : Single g (alternatives vs ne) (· ∈ vs) :=
  fun _ => by simp only [alternatives_iff,and_comm]

private theorem decided (p : Prop) [Decidable p] : decide p = true ↔ p := by simp

private theorem dotted : Single g extent Extent :=
  leaf (fun s => decided (Extent s))

private theorem place (s : Link g) : Single g (term .place) Place :=
  select (s.role (show ("place",slot) ∈ roles by simp [roles]))
    (union (fun _ => operandName_iff) (leaf (fun w => decided (Path w))))

private theorem unsigned : Single g (token "WORD-LITERAL") Unsigned :=
  fun ws => by simp only [word_literal_iff,Unsigned,exists_and_left]

private theorem word (s : Link g) : Single g (term .word) Word := by
  apply select (s.role (show ("storage-word",arg) ∈ roles by simp [roles]))
  exact union (place s) unsigned

theorem Link.single (s : Link g) (k : Role) : Single g (term k) k.valid := by
  cases k
  case name => exact fun _ => name_iff
  case tag => exact fun _ => operandName_iff
  case word => exact word s
  case place => exact place s
  case integer =>
    exact select (s.role (show ("storage-integer",intArg) ∈ roles by simp [roles]))
      (union (word s) (leaf (fun w => decided (Negative w))))
  case width => exact select (s.role (show ("bit-width",bits) ∈ roles by simp [roles])) (union verbs dotted)
  case lane => exact select (s.role (show ("lane-width",lane) ∈ roles by simp [roles])) (union verbs dotted)
  case truth => exact select (s.role (show ("boolean-literal",truth) ∈ roles by simp [roles])) verbs
  case member => exact leaf (fun w => decided (Member w))
  case layout =>
    intro ws
    rw [term,s.bytes.layout_iff]
    simp only [Role.valid,Layout,Physical.Bytes.layout_iff,exists_and_left]

end ViveProofs.CoreSyntax.Ebnf.StorageOp
