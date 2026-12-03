-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Grants
import ViveProofs.CoreSyntax.Call.Binding

/-! A nonempty explicit cut lists the channel endpoints it
    transfers and an optional side for each remaining protocol.
    Omitting a side selects the left branch. -/
namespace ViveProofs.CoreSyntax.Protocol
open Vive.Std (Library)
open Vive.Std.GrantSyntax
open Vive.Std.Primitives (grantCut?)
open Vive.Core.IR (GrantCut GrantSide)
open Header (bind_iff)

def Choice (word : Option String) (side : GrantSide) :=
  (word = none ∧ side = .left) ∨ word = some (sideName side)

theorem choice_iff : side ((w : Option String).getD "left") = .ok x ↔ Choice w x := by
  rw [side_iff]
  cases w <;> cases x <;> simp [Choice,sideName]

def Requested (imports : List Library) (ws : List String) (cut : GrantCut) :=
  ∃ pub txn, ws.Perm (listing cut.ends pub txn) ∧ Available imports cut.ends pub txn ∧
    Choice pub cut.publication ∧ Choice txn cut.transaction

def Cut (imports : List Library) (ws : List String) (cut : Option GrantCut) :=
  match cut with
  | none => ws = []
  | some result => ws ≠ [] ∧ Requested imports ws result

private theorem opened (full : (ws : List String) ≠ []) : grantCut? imports ws = .ok result ↔
    ∃ r pub txn a b, Reads imports ws [] r pub txn ∧ Choice pub a ∧ Choice txn b ∧ result = some ⟨r,a,b⟩ := by
  have some_ : ws.isEmpty = false := by simpa
  simp only [grantCut?,some_,Bool.false_eq_true,if_false,pure_bind]
  simp only [bind_iff,Prod.exists]
  constructor
  · rintro ⟨rest,p,t,raw,slots,r,ends,check⟩
    cases slots with
    | cons => contradiction
    | nil =>
      simp only [List.isEmpty_nil,if_true,pure_bind,bind_iff,pure,Except.pure,Except.ok.injEq,choice_iff] at check
      obtain ⟨a,ax,b,bx,eq⟩ := check
      exact ⟨r,p,t,a,b,⟨rest,raw,ends⟩,ax,bx,eq.symm⟩
  · rintro ⟨r,p,t,a,b,⟨rest,raw,ends⟩,ax,bx,rfl⟩
    refine ⟨rest,p,t,raw,[],r,ends,?_⟩
    simp [choice_iff.mpr ax,choice_iff.mpr bx,bind,Except.bind,pure,Except.pure]

theorem cut_iff (only : Only ws) : grantCut? imports ws = .ok x ↔ Cut imports ws x := by
  by_cases h : ws = []
  · subst ws; cases x <;> simp [grantCut?,Cut,pure,Except.pure]
  rw [opened h]
  simp only [reads_iff only,true_and]
  cases x with
  | none => simp [Cut,h]
  | some x =>
    constructor
    · rintro ⟨r,p,t,a,b,⟨perm,active⟩,one,two,eq⟩
      cases Option.some.inj eq
      exact ⟨h,p,t,perm,active,one,two⟩
    · rintro ⟨_,p,t,perm,active,one,two⟩
      exact ⟨_,p,t,_,_,⟨perm,active⟩,one,two,rfl⟩

theorem binding_only (b : Call.Binding words c) : Only c.grants := by
  obtain ⟨mode,args,_,_,g⟩ := b
  rw [g]
  intro x mem
  have yes := (List.mem_filter.mp mem).2
  have first : x.toList.head? = some '@' := eq_of_beq yes
  obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp first
  exact (Text.startsWith_iff ..).mpr ⟨tail,eq⟩

theorem call_cut : grantCut? imports (Vive.Source.Call.parse args).grants = .ok out ↔
    ∃ call, Call.Binding args call ∧ Cut imports call.grants out := by
  rw [cut_iff (binding_only (Call.parse_iff.mp rfl))]
  simp [←Call.parse_iff]

end ViveProofs.CoreSyntax.Protocol

