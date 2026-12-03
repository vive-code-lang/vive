-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.NamedRoots
import Vive.Core.Typing.Delta.Inputs

/-! Translate the named parents of a callee result to caller slots.
    Declaration checking confines each name to the formal prefix. -/
namespace Vive.Core.Check.Flow

open Typing (InputLaw formalRoots Env Roots issued)
open Result

theorem named_formal (root : n ∈ d.args.map (·.name)) (hit : slotIndex d n = .ok i) :
    i = (d.args.map (·.name)).idxOf n ∧ i < d.args.length := by
  have name := ((slotIndex_iff d n i).mp hit).2
  simp only [Proc.slots,List.map_append,List.idxOf_append,root,if_true] at name
  exact ⟨name,by rw [name]; simpa using List.idxOf_lt_length root⟩

theorem formal_origins {args : List Nat} (input : InputLaw rs d s) (arity : args.length = d.args.length)
    (o : s.origins = some ns) (hit : actualRoots d args ns = .ok v) : formalRoots d args s = some v := by
  let lookup := fun (name : String) => args[(d.args.map (·.name)).idxOf name]?.getD args.length
  have proof := origin_map (g := lookup) (fun n mem _ run => by
    obtain ⟨i,ok,value⟩ := bind_ok run
    have named := input.names n (by simpa [Slot.roots,o] using mem)
    obtain ⟨eq,bound⟩ := named_formal named ok
    have index : i < args.length := by omega
    simp only [lookup,←eq,index,getElem?_pos,Option.getD_some]
    exact (Except.ok.inj value).symm.trans (getElem!_pos args i index)) hit
  unfold formalRoots Typing.origins
  rw [o,proof]
  rfl

theorem formal_union (no : s.productRoots? = none) (hit : formalRoots d args s = some v) :
    LoanOrigin.choices v.first v.roots.tail none = v := by
  unfold formalRoots Typing.origins at hit
  cases eq : s.origins <;> rw [eq] at hit <;> try contradiction
  rename_i names
  cases names
  case product => simp [Slot.productRoots?,eq,LoanOrigin.product?] at no
  all_goals cases Option.some.inj hit; rfl

structure Parents (c : TransferScope) (g : Env) : Prop where
  slots : ∀ i, c.slot i = slotAt c.decl i
  ty : ∀ i, (c.slot i).ty = g.ty i
  none_ : ∀ i, (c.slot i).origins = none → g.roots i = none
  named : ∀ i ns v, (c.slot i).origins = some ns → declaredLoan c.decl ns = .ok v → g.roots i = some v

/-- The ordinary issuer validates every alternative against the
    declared roots, following descriptors through the incoming frame. -/
theorem Parents.sources (parent : Parents c g) (out : borrowState c.decl s i first field rest = .ok v) :
    Typing.From g s i (.choices first rest field) := by
  unfold borrowState at out
  have same : (fun j => (slotAt c.decl j).ty.isLoan) = (fun j => (g.ty j).isLoan) :=
    funext fun j => congrArg Ty.isLoan ((congrArg (fun x : Slot => x.ty) (parent.slots j).symm).trans (parent.ty j))
  rw [same] at out
  simp only [←parent.slots] at out
  cases orig : (c.slot i).origins <;> simp only [orig] at out
  · simp [Typing.From,parent.none_ _ orig]
  obtain ⟨rs,read,out⟩ := bind_ok out
  have roots := parent.named _ _ _ orig read
  split at out <;> try contradiction
  rename_i ok
  intro want hit j member
  simp only [Option.mem_toList,roots,Option.some.injEq] at hit
  cases Option.some.inj hit
  apply CoveredBy.accepts_sound
  have included : j ∈ first :: rest := by cases rest <;> exact member
  exact List.all_eq_true.mp ok j included

theorem loan_eq {a b : Roots} (same : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try contradiction
  case exact.exact x a y b =>
    change (x == y && a == b) = true at same
    simp_all
  case product.product x a y b =>
    change (x == y && a == b) = true at same
    simp_all
  case alternatives.alternatives x y xs u v vs =>
    change (x == u && (y == v && xs == vs)) = true at same
    simp_all

theorem Parents.borrow (h : Parents c g) (out : borrowState c.decl s i first none rest = .ok v) :
    v = issued g i (.choices first rest none) := by
  simp only [borrowState,←h.slots] at out
  cases eq : (c.slot i).origins <;> simp only [eq] at out
  · cases Except.ok.inj out
    simp [issued,h.none_ _ eq,SlotState.fromOrigins]
  obtain ⟨ns,named,out⟩ := bind_ok out
  have actual := h.named _ _ _ eq named
  unfold issued
  rw [actual,←h.ty]
  split at out <;> try contradiction
  split at out <;> cases Except.ok.inj out <;> simp [*,SlotState.fromOrigins]

end Vive.Core.Check.Flow
