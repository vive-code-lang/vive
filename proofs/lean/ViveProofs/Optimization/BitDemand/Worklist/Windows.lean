-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Closure

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open Vive.Core.BitDemand (Plan Footprint window?)
private abbrev Windows := Std.HashMap Nat Footprint

def key : Operation Binding Word → Option (ByteLayout × SSA.Value)
  | .byteLoad (.value _ _ (some v) _) _ _ l | .octetLoad (.value _ _ (some v) _) _ _ l => some (l,v)
  | _ => none

def source (c : Context) (pc : Nat) : Option (ByteLayout × SSA.Value) := do
  let site ← c.p.graph.sites[pc]?
  let .step op .. := site.instruction | none
  key op

def demandAt (c : Context) (d : Demand) (pc : Nat) := ((source c pc).map fun x => mask d x.2).getD all

def field (c : Context) (d : Demand) (pc : Nat) : Option Footprint :=
  (source c pc).bind (fun x => window? x.1 (mask d x.2))

private def assign (windows : Windows) (pc : Nat) (w : Option Footprint) := match w with
  | some f => windows.insert pc f
  | none => windows

private def Waiting (c : Context) (d : Demand) (xs : List Nat) (w : Windows) :=
  ∀ pc : Nat, w[pc]? = field c d pc ∨ w[pc]? = none ∧ pc ∈ xs

private theorem Waiting.put (h : Waiting c d (pc :: xs) w) : Waiting c d xs (assign w pc (field c d pc)) := by
  intro i
  specialize h i
  by_cases eq : pc = i
  · subst i
    cases f : field c d pc <;> simp [assign,f] at * <;> exact .inl h
  · cases f : field c d pc <;> simpa [assign,Std.HashMap.getElem?_insert,eq,Ne.symm eq] using h

def Projected (c : Context) (d : Demand) (p : Plan) := ∀ pc : Nat, p.windows[pc]? = field c d pc

private theorem traverse (xs : List Nat) (start : Plan) (cache : Cache)
    (f : (pc : Nat) → pc ∈ xs → Plan → StateM Cache (ForInStep Plan))
    (ready : Waiting c d xs start.windows)
    (put : ∀ pc mem p s, ∃ q, (f pc mem p s).1 = .yield q ∧ q.windows = assign p.windows pc (field c d pc)) :
    Projected c d ((forIn' xs start f) cache).1 := by
  induction xs generalizing start cache with
  | nil =>
    rw [List.forIn'_nil]
    exact fun pc => (ready pc).resolve_right (by simp)
  | cons pc tail ih =>
    obtain ⟨q,hit,update⟩ := put pc (.head _) start cache
    have pending : Waiting c d tail q.windows := update ▸ ready.put
    rw [List.forIn'_cons]
    simp only [bind,StateT.bind]
    cases step : f pc (.head _) start cache
    simp only [step] at hit
    simp only [hit]
    exact ih _ _ _ pending (fun x mem => put x (.tail _ mem))

/-- Exact lookup of each projected footprint, including absent
entries at sites without a narrower read. -/
theorem projection (c : Context) (d : Demand) (s : Cache) :
    Projected c d (Vive.Core.BitDemand.projection c d s).1 := by
  unfold Vive.Core.BitDemand.projection
  dsimp only
  rw [bind_pure,Std.Range.forIn'_eq_forIn'_range']
  apply traverse
  · intro pc
    by_cases within : pc < c.p.graph.sites.size
    · exact .inr ⟨by simp,by simpa [List.mem_range'] using within⟩
    · left
      simp [field,source,Array.getElem?_eq_none (Nat.le_of_not_gt within)]
  · intro pc mem p t
    dsimp only
    unfold field source
    have inside_ : pc < c.p.graph.sites.size := by simpa [List.mem_range'] using mem
    rw [Array.getElem?_eq_getElem inside_]
    simp only [bind,Option.bind,StateT.bind]
    cases c.p.graph.sites[pc].instruction with
    | step op i j =>
      fun_cases key op <;> simp_all only [key,mask,Option.bind]
      all_goals repeat' first
        | exact ⟨_,rfl,rfl⟩
        | simp_all only [bind,StateT.bind,Option.bind,StateT.pure,pure,assign]
        | split
      all_goals exfalso; solve_by_elim
    | _ => exact ⟨_,rfl,rfl⟩

end ViveProofs.Optimization.BitDemand.Worklist
