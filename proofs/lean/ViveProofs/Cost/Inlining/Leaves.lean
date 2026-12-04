-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Bounds

/-! In shared mode, the automatic policy only expands single-use leaves. The actual recursive emitter charges at most one nested layer. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Surface.CallPlan (Mode)
open Export (Rates)

abbrev physical (g : Graph) := g.physical.order.toList
abbrev localDecl (g : Graph) := g.decls.get!
abbrev edges (g : Graph) (x : String) := Export.calls (localDecl g x).body.toList
abbrev homesAt (i : Input) (g : Graph) (x : String) := slots (localDecl g x) (x == i.entry)
abbrev linesAt (g : Graph) (x : String) := (localDecl g x).body.size

def Leaves (i : Input) (g : Graph) (m : Mode) :=
  ∀ x ∈ (plan i g m).selected, Export.Leaf (Export.physicalCalls i) i.entry x

theorem folding_leaves (p : Export.Prepared i g) (shared : (choose g i.entry m).selected = .shared) : Leaves i g m := by
  intro x mem
  obtain ⟨_,_,_,h⟩ := (Export.candidates_iff p m x).mp mem
  rcases h with yes | ok
  · rw [yes] at shared; contradiction
  exact ok.2.2

theorem candidate (p : Export.Prepared i g) (mem : x ∈ (plan i g m).selected) : x ∈ physical g := by
  rw [physical,p.physical,CallPlan.reachable]
  exact ((Export.candidates_iff p _ _).mp mem).1

theorem enabled (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (xmem : x ∈ physical g) (use_ : y ∈ (plan i g m).selected) (direct : y ∈ edges g x) :
    y ∈ CallPlan.children (Export.physicalCalls i) x := by
  have normalized := normal_candidate p idx use_
  have inside := candidate p use_
  unfold edges localDecl at direct
  rw [p.decls] at direct
  exact idx.link normalized (p.reached idx xmem) (p.reached idx inside) direct

def base (i : Input) (g : Graph) : Rates := fun x =>
  ⟨homesAt i g x,6 + 3*homesAt i g x + 2*linesAt g x⟩

def active (i : Input) (g : Graph) (m : Mode) (f : String→Nat) (x : String) :=
  if (plan i g m).selected.contains x then f x else 0

def copies (i : Input) (g : Graph) (m : Mode) (f : String→Nat) (x : String) := weight (active i g m f) (edges g x)

def layer (i : Input) (g : Graph) (m : Mode) : Rates := fun x =>
  let r := base i g
  ⟨(r x).slots + copies i g m (fun y=>(r y).slots) x,(r x).lines + copies i g m (fun y=>(r y).lines) x⟩

theorem terminal (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaves : Leaves i g m)
    (end_ : x ∈ (plan i g m).selected) (f : String→Nat) : copies i g m f x = 0 := by
  have own := (leaves x end_).2.1
  have each : ∀ y ∈ edges g x, active i g m f y ≤ 0 := by
    intro y at_
    unfold active
    split
    · rename_i fetch
      have edge := enabled p idx (candidate p end_) (Std.HashSet.mem_iff_contains.mpr fetch) at_
      rw [own] at edge
      contradiction
    exact Nat.le_refl _
  unfold copies
  have bound := Worklist.weight_le _ _ each
  simpa using bound

theorem leaf_rate (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaves : Leaves i g m)
    (end_ : x ∈ (plan i g m).selected) : layer i g m x = base i g x := by
  simp only [layer,terminal p idx leaves end_,Nat.add_zero]

theorem leaf_fee (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaves : Leaves i g m) :
    fee (plan i g m) (layer i g m) = fee (plan i g m) (base i g) := by
  funext x
  unfold fee
  split
  · exact leaf_rate p idx leaves (Std.HashSet.mem_iff_contains.mpr (by assumption))
  rfl

private theorem width (f : Rates) : (fun x=>(fee (plan i g m) f x).slots) = active i g m (fun x=>(f x).slots) := by
  funext x; unfold fee active; split <;> rfl

private theorem length (f : Rates) : (fun x=>(fee (plan i g m) f x).lines) = active i g m (fun x=>(f x).lines) := by
  funext x; unfold fee active; split <;> rfl

theorem shared_plan (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaves : Leaves i g m) :
    Allowance (plan i g m) i.entry (physical g) (layer i g m) := by
  refine ⟨fun _ _ _ take=>candidate p take.1,?_,?_⟩
  · intro n d _ hit
    change g.decls[n]? = some d at hit
    rw [leaf_fee p idx leaves,width]
    simp only [layer,base,homesAt,edges,localDecl,copies,read_decl hit]
    exact Nat.le_refl _
  intro n d _ hit
  change g.decls[n]? = some d at hit
  rw [leaf_fee p idx leaves,length]
  simp only [layer,base,homesAt,edges,localDecl,copies,linesAt,read_decl hit]
  exact Nat.le_refl _

end ViveProofs.Cost.Inlining
