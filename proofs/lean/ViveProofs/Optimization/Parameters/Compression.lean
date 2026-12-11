-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Joins
import ViveProofs.Optimization.Parameters.Edges

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

abbrev Table := MProd (List SSA.Value) (MProd (Std.HashMap Edge SSA.Value) (Std.HashSet SSA.Value))
abbrev blank : Table := ⟨[],{},{}⟩

def update (common : SSA.Value) (t : Table) (row : Row) : Table :=
  let (e,v) := row
  let values := if t.snd.snd.contains v then t.fst else v :: t.fst
  let overrides := if v = common then t.snd.fst else t.snd.fst.insert e v
  let seen := if t.snd.snd.contains v then t.snd.snd else t.snd.snd.insert v
  ⟨values,overrides,seen⟩

def packed (value : SSA.Value) (edges : List Edge) (arity : Nat) (common : SSA.Value) (rows : List Row) : Parameter :=
  let t := rows.foldl (update common) blank
  ⟨value,edges,arity,common,t.2.1,t.1.reverse⟩

theorem small (two : arity ≤ 2) : Parameter.pack v es arity xs = ⟨v,es,arity,.vacant,{},xs.map Prod.snd⟩ := by
  simp [Parameter.pack,two,Id.run]

private theorem run {f : Row → Table → Id (ForInStep Table)} {xs : List Row}
    (h : ∀ x t, f x t = .yield (update common t x)) : forIn xs blank f = xs.foldl (update common) blank := by
  rw [show f = fun x t => pure (.yield (update common t x)) from funext fun x => funext (h x)]
  exact List.forIn_pure_yield_eq_foldl _ _

theorem compressed (many : ¬arity ≤ 2) : ∃ common, Parameter.pack v es arity xs = packed v es arity common xs := by
  refine ⟨(Parameter.pack v es arity xs).common,?_⟩
  unfold Parameter.pack
  dsimp only
  rw [if_neg many]
  simp only [pure_bind]
  dsimp only [Id.run,bind,pure]
  rw [run]
  · rfl
  · intro x t
    unfold update
    dsimp only
    simp only [bne_iff_ne]
    split <;> split <;> simp_all

end ViveProofs.Optimization.Parameters
