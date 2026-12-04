-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Origin.Markers
import ViveProofs.CoreSyntax.Types.Expression
import Vive.Source.Targets
import Vive.Source.Call

/-! Correspondence of two ordered lists of restrictions. Match the
    original request to the actual checked application by its physical
    location, callee and entire policy. For each permit, the selected
    source input is the caller slot passed at that ordinal. -/
namespace ViveProofs.CoreSyntax.Policy.Origin
open Vive.Core (Proc Line Checked CheckedProc)
open Vive.Core.Effects (Permit)
open Vive.Source (Invocation)
open Types (Each)

def given (p : Proc) (c : Invocation) := c.binding.operands.getD (p.args.map (·.name))

def called (q : CheckedProc) (b : Issue) (k : Nat) :=
  b.places[k]?.bind fun i => q.decl.slots[i]?.map (·.name)

def Roots (names : List String) (q : CheckedProc) (b : Issue) :=
  ∀ p ∈ b.src.permits, ∃ name i, names[p.slot]? = some name ∧
    b.places[p.slot]? = some i ∧ q.decl.slots[i]?.map (·.name) = some name

def roots (names : List String) (q : CheckedProc) (b : Issue) :=
  b.src.permits.all fun p => (names[p.slot]?).isSome && (names[p.slot]? == called q b p.slot)

theorem roots_iff : roots names q b ↔ Roots names q b := by
  unfold roots Roots
  simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists]
  constructor
  · intro h ps mem
    obtain ⟨⟨name,hit⟩,eq⟩ := h ps mem
    obtain ⟨i,at_,named⟩ := Option.bind_eq_some.mp (eq.symm.trans hit)
    exact ⟨name,i,hit,at_,named⟩
  · intro h ps mem
    obtain ⟨name,i,hit,at_,named⟩ := h ps mem
    exact ⟨⟨name,hit⟩,by simp [called,hit,at_,named]⟩

def Matches (p : Proc) (q : CheckedProc) (a : Marker) (b : Issue) :=
  a.permits = b.src.permits ∧ a.line.location = b.src.line.location ∧
    ∃ c, a.line.content.call? = .ok (some c) ∧ Vive.Source.Targets.name c.target = b.app.name ∧ Roots (given p c) q b

def agrees (p : Proc) (q : CheckedProc) (a : Marker) (b : Issue) :=
  decide (a.permits = b.src.permits) && a.line.location == b.src.line.location &&
    match a.line.content.call? with
    | .ok (some c) => Vive.Source.Targets.name c.target == b.app.name && roots (given p c) q b
    | _ => false

theorem agrees_iff : agrees p q a b ↔ Matches p q a b := by
  unfold agrees Matches
  cases a.line.content.call? with
  | error _ => simp
  | ok c => cases c <;> simp [roots_iff,and_assoc]

def correlate (p : Proc) (q : CheckedProc) : List Marker → List Issue → Bool
  | [], [] => true
  | a::xs,b::ys => agrees p q a b && correlate p q xs ys
  | _,_ => false

theorem correlate_iff : correlate p q xs ys ↔ Each (Matches p q) xs ys := by
  constructor
  · induction xs generalizing ys with
    | nil => cases ys <;> simp [correlate]; exact .nil
    | cons a xs ih =>
      cases ys with
      | nil => simp [correlate]
      | cons b ys =>
        simp only [correlate,Bool.and_eq_true,agrees_iff]
        exact fun h => .cons h.1 (ih h.2)
  · intro h
    induction h with
    | nil => rfl
    | cons x _ ih => simp [correlate,agrees_iff.mpr x,ih]

def Preserved (p : Proc) (q : CheckedProc) :=
  p.origin = q.decl.origin ∧ p.params = q.decl.params ∧ Each (Matches p q) (markers p) (issues q)

def Complete (src : Vive.Core.Program) (g : Checked) :=
  ∀ p ∈ src.procs, markers p ≠ [] → ∃ q, g.findProc? p.name = some q ∧ Preserved p q

def keeps (g : Checked) (p : Proc) :=
  let ms := markers p
  ms.isEmpty || (g.findProc? p.name).any fun q =>
    p.origin == q.decl.origin && p.params == q.decl.params && correlate p q ms (issues q)

theorem keeps_iff : keeps g p ↔ (markers p ≠ [] → ∃ q, g.findProc? p.name = some q ∧ Preserved p q) := by
  unfold keeps Preserved
  cases g.findProc? p.name <;> cases markers p <;> simp [correlate_iff,and_assoc]

def coherent (src : Vive.Core.Program) (g : Checked) := src.procs.all (keeps g)
theorem coherent_iff : coherent p g ↔ Complete p g := by simp only [coherent,List.all_eq_true,keeps_iff,Complete]

theorem Preserved.forward (pair : Preserved p q) (hit : Pending p m) :
    ∃ b, Issued q b ∧ Matches p q m b := by
  obtain ⟨b,in_,same⟩ := pair.2.2.left (markers_iff.mpr hit)
  exact ⟨b,issues_iff.mp in_,same⟩

theorem Preserved.backward (pair : Preserved p q) (hit : Issued q b) :
    ∃ m, Pending p m ∧ Matches p q m b := by
  obtain ⟨m,in_,same⟩ := pair.2.2.right (issues_iff.mpr hit)
  exact ⟨m,markers_iff.mp in_,same⟩

end ViveProofs.CoreSyntax.Policy.Origin
