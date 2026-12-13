-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Operands
import Vive.Core.Typing.Traversal

/-! Primitive instructions have no call actuals. For a typed primitive,
    the slots that gain occupancy are disjoint from those that lose it. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core Typing

def Primitive : Op → Prop
  | .call .. | .bank .cleanup => False
  | _ => True

def Changes : IR.Role → Prop
  | .write | .take | .clear | .update => True
  | _ => False

def Local (xs : List (IR.Role × Nat)) := ∀ j, (.actual,j) ∉ xs

namespace Availability

def Gains (op : Op) (i : Nat) := (.write,i) ∈ (operands op).1 ∨ (.update,i) ∈ (operands op).1

def Loses (op : Op) (i : Nat) := (.take,i) ∈ (operands op).1 ∨ (.clear,i) ∈ (operands op).1

def Disjoint (op : Op) := ∀ i, Gains op i → ¬Loses op i

end Availability
open Availability

private def Roles (op : Op) :=
  Local (operands op).1 ∧ ∀ g, Shape g op → Disjoint op

/-- Without consuming roles, disjointness is independent of typing. -/
private theorem retained (op : Op)
    (all : (operands op).1.all fun p => !(p.1 matches .actual | .take | .clear)) :
    Roles op := by
  have keep := List.all_eq_true.mp all
  constructor
  · intro i mem
    exact Bool.noConfusion (keep _ mem)
  rintro _ _ i _ (take | clear)
  · exact Bool.noConfusion (keep _ take)
  · exact Bool.noConfusion (keep _ clear)

private theorem roles (h : Primitive op) : Roles op := by
  cases op <;> try contradiction
  case' destination arg | object arg | host arg | protocol arg | bank arg | scalar _ arg => cases arg
  case' caseOf _ _ _ b | returnOctets _ _ b | object.restore _ _ _ _ b => cases b
  case' openWindow w => obtain ⟨a,b,c,d,s⟩ := w; cases s
  all_goals try { apply retained; rw [Traversal.operands_eq]; rfl }
  all_goals
    simp [Roles,Local,Disjoint,Gains,Loses,Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,
      Traversal.recordSlot_run,Traversal.recordArg_run,OpenArg.reads_state,Traversal.slots_run,Traversal.args_run]
  case move => exact fun _ ty same => ty.1 same.symm
  case pack | inject => exact fun _ ty => (List.nodup_cons.mp ty.1).1
  case caseOf.false | unpack =>
    rintro _ ty _ item rfl
    exact (List.nodup_cons.mp ty.1).1 item
  all_goals
    rintro g ty rfl
    simp only [Shape,Destination,Object] at ty
  case object.openPrefix | object.closePrefix =>
    obtain ⟨_,_,src,dst⟩ := ty
    cases src.symm.trans dst
  case cellStorage narrow =>
    obtain ⟨_,_,src,dst⟩ := ty
    have same := src.symm.trans dst
    cases narrow <;> contradiction
  case destination.finish | compactOpen | compactClose =>
    simp at ty
    obtain ⟨one,t,_,eq⟩ := ty
    rw [←eq] at one
    contradiction
  all_goals have eq := congrArg sizeOf ty; simp at eq

theorem Primitive.local_ (op : Op) (h : Primitive op) : Local (operands op).1 :=
  (roles h).1

theorem Availability.disjoint (is_ : Primitive op) (types : Shape g op) : Disjoint op :=
  (roles is_).2 g types

end ViveProofs.Optimization.Naming
