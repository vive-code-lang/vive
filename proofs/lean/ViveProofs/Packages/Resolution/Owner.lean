-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Methods

/-! The author of a policy binding owns its nominal receiver, or owns
    the policy for a primitive receiver. An ordinary specialization
    belongs to the module that declared the generic procedure. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Methods

def CanBind (records : List Record) (b : MethodBinding) (m : Proc) :=
  if m.isMethod || m.policyDefault then
    match b.types.head? with
    | some (.named n _) => ∃ r, findDecl? records Record.name n = some r ∧ r.origin = b.origin
    | some _ => m.origin = b.origin
    | none => False
  else
    m.params ≠ [] ∧ m.nativeLeaf = none ∧ m.byteMap = none ∧
    m.tabulate = none ∧ m.origin = b.origin

private theorem test (g : Bool) (f : Result α) (err : String) :
    (if g then f else throw err) = .ok a ↔ g = true ∧ f = .ok a := by cases g <;> simp

theorem owner_iff (names : Thunk (RecordIndex records)) (b : MethodBinding) (m : Proc) :
    checkOwner names b m = .ok () ↔ CanBind records b m := by
  unfold checkOwner CanBind
  cases hp : m.isMethod || m.policyDefault with
  | true =>
    cases e : b.types.head? with
    | none => simp [registrar,bind,Except.bind]
    | some ty =>
      cases ty <;> try simp [registrar,test,pure,Except.pure,bind,Except.bind]
      rename_i n args
      cases f : findDecl? records Record.name n <;>
        simp [registrar,Check.requireRecord,RecordIndex.lookup_eq,f,test,pure,Except.pure,bind,Except.bind]
  | false =>
    simp [registrar,test,pure,Except.pure,bind,Except.bind,and_assoc]
    split <;> simp_all [and_assoc]

def OpenArguments (b : MethodBinding) (m : Proc) (t : Option Ty) :=
  b.types.length + b.openArity = m.params.length ∧
    ((b.openArity = 0 ∧ t = none) ∨ (b.openArity ≠ 0 ∧ m.isMethod ∧
      ∃ n args, b.types = [.named n args] ∧ t = some (.named n args)))

theorem receiver_iff (b : MethodBinding) (m : Proc) : receiverType b m = .ok ty ↔ OpenArguments b m ty := by
  unfold receiverType OpenArguments
  by_cases arity : b.types.length + b.openArity = m.params.length
  case neg => simp [arity,bind,Except.bind]
  simp only [arity,beq_self_eq_true,if_true,pure_bind,true_and]
  by_cases zero : b.openArity = 0
  · simp [zero,pure,Except.pure]
    exact eq_comm
  by_cases method : m.isMethod
  case neg => simp [zero,method,bind,Except.bind]
  simp only [zero,false_and,false_or,method,beq_eq_false_iff_ne.mpr zero,Bool.false_eq_true,if_false,if_true,pure_bind,true_and]
  simp only [ne_eq,zero,not_false_eq_true,true_and]
  split
  · rename_i h
    simp [h,pure,Except.pure,and_assoc,eq_comm]
  · simp_all

end ViveProofs.Packages.Resolution
