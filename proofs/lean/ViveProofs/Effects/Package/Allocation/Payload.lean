-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Fields
import ViveProofs.Effects.Package.Allocation.Checked

/-! The physical row order follows the constructor payload. Every
    test lies inside the emitted frame, and all tests hold exactly
    when each field passes its structural check. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Layout (Field)
open Vive.Surface.Package.Plan (Output Both)
open ViveProofs.Parser.Declarations (Covers spellings)
open Vive.Surface.Package (ranges)
open Vive.Compiler.Package (WordContract)
def localRows (e : TypeEnv) (edge : String) (a : Table) (p : Payload) : List WordContract :=
  match a[p.1.text]? with
  | some o => ((ranges e p.2.type 0 edge).map o.place).toList
  | none => []

def requirements (e : TypeEnv) (edge : String) (a : Table) (ps : List Payload) :=
  ps.flatMap (localRows e edge a)

private abbrev Acc := MProd (Array WordContract) (Array String)

private def push (e : TypeEnv) (site edge : String) (assigned : Table) (arg : Payload) (p : Acc) :
    Package.Result (ForInStep Acc) := do
  let (n,f) := arg
  let some g := assigned[n.text]? | throw s!"{site}: missing output {n.text}"
  return .yield ⟨p.1 ++ (ranges e f.type 0 edge).map g.place, p.2 ++ g.names⟩

private theorem collected (args : List Payload) (ok : forIn args p (push e site edge a) = .ok out) :
    out.1.toList = p.1.toList ++ requirements e edge a args ∧
    out.2.toList = p.2.toList ++ groupNames a (args.map Prod.fst) := by
  induction args generalizing p with
  | nil => cases ok; simp [requirements,groupNames]
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨_,one,tail⟩ := bind_ok ok
    obtain ⟨n,f⟩ := x
    cases hit : a[n.text]? <;> simp [push,hit] at one
    cases one
    simpa [groupNames,requirements,localRows,hit] using ih tail

theorem payload_rows (ok : Package.Plan.payload e site edge a ps = .ok out) :
    out.1.toList = groupNames a (ps.toList.map Prod.fst) ∧ out.2.toList = requirements e edge a ps.toList := by
  obtain ⟨⟨rows,names⟩,run,eq⟩ := bind_ok ok
  cases eq
  change forIn ps ⟨#[],#[]⟩ (push e site edge a) = .ok ⟨rows,names⟩ at run
  rw [←Array.forIn_toList] at run
  exact (collected _ run).symm

open ViveProofs.Surface.Layout.Contracts (Checked)
open ViveProofs.Surface.Layout.Representation (CompleteSource)
open ViveProofs.Packages.Refinements (Representable)

def Placed (e : TypeEnv) (s : Slots) (a : Table) (ps : List Payload) :=
  ∀ p ∈ ps, ∃ o, a[p.1.text]? = some o ∧ o.type = p.2.type ∧ Addressed e s o

theorem Stock.placed (h : Stock e q) (ok : Fits q.assigned ps) : Placed e q.result.slots q.assigned ps :=
  fun p m => let ⟨o,k,t⟩ := ok p m; ⟨o,k,t,h.assigned _ _ k⟩

theorem Placed.kept (ok : Placed e s a ps) (more : Retained s t) : Placed e t a ps :=
  fun p m => let ⟨o,k,t,h⟩ := ok p m; ⟨o,k,t,h.kept more⟩

def Holds (e : TypeEnv) (a : Table) (args : List Payload) (vals : Array (Option UInt64)) :=
  ∀ p ∈ args, ∃ o, a[p.1.text]? = some o ∧ Checked e (gather o vals) p.2.type 0

theorem Placed.accepts (h : Placed e s a ps) (schema : CompleteSource e) :
    (requirements e edge a ps).all (·.accepts vals) ↔ Holds e a ps vals := by
  have each (p) (m : p ∈ ps) : (∀ r ∈ localRows e edge a p, r.accepts vals) ↔
      ∃ o, a[p.1.text]? = some o ∧ Checked e (gather o vals) p.2.type 0 := by
    obtain ⟨o,k,t,valid⟩ := h p m
    rw [localRows,k]
    have iff_ := placed_checked (vals := vals) (edge := edge) schema o (t ▸ valid.width)
    rw [Array.all_eq_true_iff_forall_mem] at iff_
    simpa only [k,Option.some.injEq,exists_eq_left',Array.mem_toList] using iff_
  rw [requirements,List.all_eq_true,List.forall_mem_flatMap]
  exact ⟨fun ok p m => (each p m).mp (ok p m),fun ok p m => (each p m).mpr (ok p m)⟩

def ValidWord (s : Slots) (edge : String) (r : WordContract) :=
  r.«when» = edge ∧ Representable r ∧ Covered r s.formals.size

theorem Addressed.index (h : Addressed e s o) (bound : i < o.lanes.size) :
    o.lanes[i]!.index < s.formals.size := by
  rw [getElem!_pos o.lanes _ bound]
  exact (Array.getElem?_eq_some_iff.mp (h.lanes _ (Array.getElem_mem _))).1

theorem Placed.valid (h : Placed e s a ps) (schema : CompleteSource e)
    (row : r ∈ requirements e edge a ps) : ValidWord s edge r := by
  obtain ⟨p,m,issued⟩ := List.mem_flatMap.mp row
  obtain ⟨o,k,t,addresses⟩ := h p m
  rw [localRows,k,←t] at issued
  obtain ⟨r,hit,rfl⟩ := Array.mem_map.mp (Array.mem_toList.mp issued)
  have shape := Surface.Layout.Contracts.carrier_bounds schema hit
  have fits := covered schema hit
  rw [←addresses.width] at fits
  refine ⟨shape.exit_,shape.interval,addresses.index fits.1,?_⟩
  intro guard left
  obtain ⟨prior,hit,rfl⟩ := List.mem_map.mp left
  exact addresses.index (fits.2 _ hit)

end ViveProofs.Effects.Package.Allocation
