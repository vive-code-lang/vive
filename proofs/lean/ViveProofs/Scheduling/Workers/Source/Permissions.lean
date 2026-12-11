-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Control
import ViveProofs.Scheduling.Workers.Location

/-! Read and write rules are stated on lexical syntax with the solved
    site table. Every checked operand and branch has an authored
    counterpart subject to the same rule. -/
namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open ViveProofs.Surface.Rewrite (Expression Paired Block Sites)
open Scope.Windows (TypedAt)

namespace Tree

private theorem translate {r : α → β → Prop} {a : α → Array α} {b : β → Array β}
    (step : ∀ x y, r x y → ∀ s ∈ a x, ∃ t ∈ b y, r s t)
    (rel : r x y) (path : Contains a x s) : ∃ t, Contains b y t ∧ r s t := by
  induction path generalizing y with
  | here => exact ⟨_,.here,rel⟩
  | through mem _ ih =>
    obtain ⟨item,hit,next⟩ := step _ _ rel _ mem
    obtain ⟨t,walk,last⟩ := ih next
    exact ⟨t,.through hit walk,last⟩

theorem invariant {r : α → α → Prop} {children : α → Array α} {rule : α → Prop}
    (forward : ∀ x y, r x y → ∀ s ∈ children x, ∃ t ∈ children y, r s t)
    (back : ∀ x y, r x y → ∀ t ∈ children y, ∃ s ∈ children x, r s t)
    (same : ∀ x y, r x y → (rule x ↔ rule y)) (rel : r x y) :
    Every children rule x ↔ Every children rule y := by
  constructor
  · intro proof t path
    obtain ⟨s,reach,end_⟩ := translate (r := fun a b => r b a) (fun a b => back b a) rel path
    exact (same _ _ end_).mp (proof _ reach)
  · intro proof s path
    obtain ⟨t,reach,end_⟩ := translate forward rel path
    exact (same _ _ end_).mpr (proof _ reach)

end Tree

namespace Source

private theorem typed (h : Expression p x y) (sites : Sites p) : TypedAt fn x ty ↔ TypedAt fn y ty := by
  unfold TypedAt
  rw [h.site sites]

private theorem root (h : Expression p x y) : ReadRoot fn x ↔ ReadRoot fn y := by cases h <;> simp [ReadRoot]

private theorem edit_root (h : Expression p x y) : EditRoot fn x ↔ EditRoot fn y := by cases h <;> simp [EditRoot]

private theorem length (h : Expression p x y) (role : TokenRole) :
    editLength fn mode x f = editLength fn mode y {f with role} := by
  cases h <;> simp [editLength,editName]

theorem read (h : Expression p x y) (sites : Sites p) : Read env fn mode x ↔ Read env fn mode y := by
  cases h <;> try rfl
  case field e _ => simp only [Read,typed e sites,root e,edit_root e]
  case index e _ => simp only [Read,typed e sites,root e,edit_root e]

private theorem arms (h : Paired (ViveProofs.Surface.Rewrite.ValueArm p) xs ys) :
    Paired (Expression p) (xs.map (·.2.2.2)) (ys.map (·.2.2.2)) := by
  have project {x y} (pair : ViveProofs.Surface.Rewrite.ValueArm p x y) : Expression p x.2.2.2 y.2.2.2 := by
    cases pair; assumption
  refine ⟨by simpa using h.1,?_⟩
  intro i a b
  simp only [Array.getElem_map]
  exact project (h.2 i _ _)

private theorem operands_pair (h : Expression p x y) : Paired (Expression p) (operands fn mode x) (operands fn mode y) := by
  cases h <;> simp only [operands]
  case call _ n args => exact ⟨n,args⟩
  case matchValue e n rows => exact (Paired.one e).append (arms ⟨n,rows⟩)
  case binary a b => exact Paired.two a b
  case' field role e _ => rw [length e role]; split
  all_goals first | exact Paired.one (by assumption) | exact ⟨rfl,by simp [ViveProofs.Surface.Rewrite.Each]⟩

theorem readable (h : Expression p x y) (sites : Sites p) : Readable env fn mode x ↔ Readable env fn mode y :=
  Tree.invariant (r := Expression p) (fun _ _ rel _ m => (operands_pair rel).mem_left m)
    (fun _ _ rel _ m => (operands_pair rel).mem_right m) (fun _ _ rel => read rel sites) h

private theorem values_pair (h : ViveProofs.Surface.Rewrite.Statement p x y) : Paired (Expression p) (values x) (values y) := by
  cases h <;> simp only [values,Option.toArray]
  case store a b => exact Paired.two a b
  all_goals first | exact Paired.one (by assumption) | exact ⟨rfl,by simp [ViveProofs.Surface.Rewrite.Each]⟩

theorem allows (h : ViveProofs.Surface.Rewrite.Statement p x y) (sites : Sites p) : Allows env fn mode x ↔ Allows env fn mode y := by
  have act : Action fn mode x ↔ Action fn mode y := by cases h <;> rfl
  exact and_congr act (Paired.forall_iff ((values_pair h).adapt fun _ _ _ rel => readable rel sites))

theorem statement (h : ViveProofs.Surface.Rewrite.Statement p x y) (sites : Sites p) :
    Statement env fn mode x ↔ Statement env fn mode y := by
  apply Tree.invariant (r := ViveProofs.Surface.Rewrite.Statement p) _ _ (fun _ _ e => allows e sites) h
  · intro _ _ pair _ mem
    obtain ⟨xs,hit,m⟩ := Array.mem_flatten.mp mem
    obtain ⟨ys,found,blocks⟩ := pair.nested.mem_left hit
    obtain ⟨y,b,rel⟩ := Paired.mem_left blocks m
    exact ⟨y,Array.mem_flatten.mpr ⟨ys,found,b⟩,rel⟩
  · intro _ _ pair _ mem
    obtain ⟨ys,hit,m⟩ := Array.mem_flatten.mp mem
    obtain ⟨xs,found,blocks⟩ := pair.nested.mem_right hit
    obtain ⟨x,a,rel⟩ := Paired.mem_right blocks m
    exact ⟨x,Array.mem_flatten.mpr ⟨xs,found,a⟩,rel⟩

theorem body (h : Block p xs ys) (sites : Sites p) : Body env fn mode xs ↔ Body env fn mode ys :=
  Paired.forall_iff (h.adapt fun _ _ _ rel => statement rel sites)

theorem parent (h : Block p xs ys) (sites : Sites p) : ParentBody env fn xs start ↔ ParentBody env fn ys start := by
  cases start with
  | none => exact body h sites
  | some i =>
    simp only [ParentBody,h.1]
    exact and_congr (body (h.extract _ _) sites) (body (h.extract _ _) sites)

end Source

/-- The checked parent policy at the original procedure's statements.
    The exact index selected by the scope scan splits setup from later
    editable controls, including nested blocks. -/
theorem authored_control (ok : Frontend.admit g provider opts = .ok front)
    (pub : Effects.Link.Published g provider opts u d f front.checked row fn)
    (body : f.body = .statements xs) (at_ : Scope.Within xs group raw) :
    ∃ ys first edit, checkedStatements row = some ys ∧ Effects.Link.Renaming g provider opts u f xs ys ∧
      scanScopes front.checked.types row ys = .ok (some first,edit) ∧ ParentBody front.checked.types row xs edit := by
  obtain ⟨ys,read,same⟩ := source_body pub body
  obtain ⟨_,_,there,hit,_⟩ := source_group pub body at_
  cases Option.some.inj (read.symm.trans there)
  obtain ⟨first,edit,scan,proof⟩ := frontend_control ok pub.member read hit
  refine ⟨ys,first,edit,read,same,scan,?_⟩
  obtain ⟨_,_,rel⟩ := same
  exact (Source.parent rel (Effects.Link.engine_sites _ _ _)).mpr proof

end ViveProofs.Scheduling.Workers
