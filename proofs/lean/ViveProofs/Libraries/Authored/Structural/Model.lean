-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import ViveProofs.Libraries.StructuralKeys.Reader

/-! Authored structural-key primitives accept arbitrary initial state
    and an owned or borrowed operand. Equality on owned operands
    returns through the status channel. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Structural
open Reference Reference.Library IndexedSort
open StructuralKeys (Plan Relation)

structure Input (k : Plan) where
  value : Value
  live : k.Ready value
  state : UInt64
  policy : RunPolicy
  mem : Memory
structure Pair (k : Plan) extends Input k where
  other : Value
  valid : k.Ready other

def unary (shared : Bool) := if shared then StructuralKeys.single else StructuralKeys.Owned.operand
def pair (shared : Bool) := if shared then IndexedSort.pair else StructuralKeys.Owned.triple
def fold (shared : Bool) (k : Plan) (r : Input k) : Requirement :=
  ⟨unary shared r.value r.state,r.mem,r.policy,
    StructuralKeys.Owned.output true (unary shared r.value (k.fold r.value r.state)) r.mem⟩
def args (shared : Bool) (op : Relation) (r : Pair k) : Slots :=
  if !shared && op == .equality then StructuralKeys.Owned.both r.value r.other else pair shared r.value r.other r.state
def relates (shared : Bool) (op : Relation) (k : Plan) (r : Pair k) : Requirement :=
  let post := if !shared && op == .equality then
    StructuralKeys.Owned.output (k.same r.value r.other) (StructuralKeys.Owned.both r.value r.other) r.mem
    else fun ok fields t =>
      ∃ v, ok = true ∧ fields = pair shared r.value r.other v ∧ t = r.mem ∧ StructuralKeys.Answer op k r.value r.other v
  ⟨args shared op r,r.mem,r.policy,post⟩
abbrev Verified (s : I → Requirement) := Guarantee.postcondition.Proof s
def viaRef (s : ∀ initial,StructuralKeys.RelatedFrom initial op p q k) : Verified (relates true op k) p q := ⟨by
  intro r
  obtain ⟨n,t,ran,ans⟩ := s r.state r.policy r.mem _ _ r.live r.valid
  exact ⟨n,true,_,_,ran,t,rfl,rfl,rfl,ans⟩⟩
def viaFold (s : StructuralKeys.Folding p q k) : Verified (fold true k) p q := ⟨by
  intro r
  obtain ⟨n,ran⟩ := s r.policy r.mem _ r.live r.state
  exact ⟨n,true,_,_,ran,rfl,rfl,rfl⟩⟩
theorem rank_unique (h : Rank ord x y a) (g : Rank ord x y b) : a=b := by
  have high := h.left.trans g.left.symm
  have low := h.right.trans g.right.symm
  rcases h.values with h|h|h <;> rcases g.values with g|g|g <;> simp [h,g] at *

/-- A public ordering comparison on owned operands and one on their loans
    each execute to the same three-way code. The edited value can differ
    on entry. The property also holds across different selected graphs. -/
theorem agreement (own : Verified (relates false .order k) p q) (loan : Verified (relates true .order k) p' q')
    (r : Pair k) (initial : UInt64) :
    ∃ n n' code,
      Returns p r.policy n (Machine.frame q (pair false r.value r.other r.state)) r.mem true
        (pair false r.value r.other code) r.mem ∧
      Returns p' r.policy n' (Machine.frame q' (pair true r.value r.other initial)) r.mem true
        (pair true r.value r.other code) r.mem ∧ Rank k.order r.value r.other code := by
  obtain ⟨n,_,_,_,a,z,rfl,rfl,rfl,h⟩ := own.down r
  obtain ⟨m,_,_,_,b,w,rfl,rfl,rfl,g⟩ := loan.down {r with state:=initial}
  obtain rfl := rank_unique h g
  exact ⟨n,m,_,a,b,h⟩
end Structural

end ViveProofs.Libraries.Authored
