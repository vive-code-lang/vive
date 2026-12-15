-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Dependencies

/-! ABI projection onto a subset of definitions closed under calls,
    with identical declarations and instructions in the subset. -/
namespace ViveProofs.Inputs
open Vive.Core

def Same (q r : CheckedProc) := q.decl = r.decl ∧ q.code = r.code

theorem Same.rules (h : Same q r) (kind : Kind) : kind.rules q = kind.rules r := by
  cases kind
  · simp only [Kind.rules,ByteInputs.rules,ByteInputs.initial,ByteInputs.inputAt,h.1,h.2]
  · simp only [Kind.rules,ScalarInputs.wordRules,ScalarInputs.initial,ScalarInputs.inputRows,ScalarInputs.withAllowedSlots_eq]
    simp only [ScalarInputs.eligible,h.1,h.2]

theorem Same.receive (h : Same q r) : receive q xs = receive r xs := by simp only [Inputs.receive,refs,h.1]

def Shared (g h : Checked) (n : String) := (g.findProc? n).isSome ∧ (h.findProc? n).isSome

def Closed (g : Checked) := ∀ n q, g.findProc? n = some q → ∀ k, Calls q k → (g.findProc? k).isSome

structure Agreement (g h : Checked) : Prop where
  source : Distinct g
  target : Distinct h
  left : Closed g
  right : Closed h
  body : ∀ n x y, g.findProc? n = some x → h.findProc? n = some y → Same x y

variable {g h : Checked}

private theorem rule (kind : Kind) (d : Distinct g) (r : g.findProc? j.1 = some q) :
    RuleOf (kind.table g) j vs ↔ (j.2,vs) ∈ kind.rules q := by
  rw [kind.source]
  constructor
  · rintro ⟨b,m,n,mem⟩
    cases Option.some.inj ((d.find.mpr ⟨m,n⟩).symm.trans r)
    exact mem
  · exact fun m => ⟨q,(d.find.mp r).1,(d.find.mp r).2,m⟩

theorem Agreement.rules (scope : Agreement g h) (kind : Kind) :
    Portion (kind.table h) (kind.table g) (fun j => Shared g h j.1) := by
  constructor
  · intro k v vs
    obtain ⟨y,m⟩ := Option.isSome_iff_exists.mp v.2
    obtain ⟨x,read⟩ := Option.isSome_iff_exists.mp v.1
    have eq := scope.body _ _ _ read m
    rw [rule kind scope.source read,rule kind scope.target m,eq.rules]
  · intro k v vs r j mem
    obtain ⟨y,m⟩ := Option.isSome_iff_exists.mp v.2
    obtain ⟨x,n⟩ := Option.isSome_iff_exists.mp v.1
    have step := kind.called ((rule _ scope.target m).mp r) mem
    exact ⟨scope.left _ _ n _ (by unfold Calls; rw [(scope.body _ _ _ n m).2]; exact step),scope.right _ _ m _ step⟩

theorem Agreement.allowed (scope : Agreement g h) (k : Kind) (inc : Shared g h j.1) :
    k.allow h j ↔ k.allow g j := by
  rw [←k.solution,←k.solution]
  exact (scope.rules k).same inc

private theorem entry (k : Kind) (d : Distinct g) (r : g.findProc? n = some q) :
    (n,k.rules q) ∈ k.table g := by
  obtain ⟨m,eq⟩ := d.find.mp r
  exact List.mem_map.mpr ⟨q,m,Prod.ext eq rfl⟩

theorem Agreement.mask (e : Agreement g h) (k : Kind) (m : Shared g h n) :
    mask (k.table h) n = mask (k.table g) n := by
  obtain ⟨x,read⟩ := Option.isSome_iff_exists.mp m.1
  obtain ⟨y,r⟩ := Option.isSome_iff_exists.mp m.2
  have eq := e.body _ _ _ read r
  have old := entry k e.source read
  rw [eq.rules] at old
  exact (e.rules k).positions e.target.names e.source.names (entry _ e.target r) old (fun _ => m)

/-- The same worker in two closed operand graphs retains the exact
    ordered input mask when their shared declarations agree. -/
theorem Agreement.analyze (e : Agreement g h) (m : Shared g h n) :
    (InputPlan.analyze g).getD n [] = (InputPlan.analyze h).getD n [] := by
  obtain ⟨x,read⟩ := Option.isSome_iff_exists.mp m.1
  obtain ⟨y,r⟩ := Option.isSome_iff_exists.mp m.2
  have eq := e.body _ _ _ read r
  rw [ordered e.source,ordered e.target,r,read]
  change receive x (inputs g n) = receive y (inputs h n)
  simp only [inputs,eq.receive,e.mask _ m]

end ViveProofs.Inputs
