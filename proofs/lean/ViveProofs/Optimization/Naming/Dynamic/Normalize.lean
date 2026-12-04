-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Inputs
import ViveProofs.Optimization.Parameters.Overrides
import Vive.Core.SSA.Saved

/-! Every simplifier alias preserves the symbolic location of its source value. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
open Substitution (Derives Explains)
open ViveProofs.Optimization.Parameters (Overrides.map)

theorem simplify (initial : Substitution) (ps : Array Parameter) : Explains initial ps (initial.simplify ps) := by
  unfold Substitution.simplify
  split
  · exact fun _ _ h => .seed h
  let state := initial.sweep ps
  intro k v h
  change (state.val.map (fun _ w => state.val.resolve w))[k]? = some v at h
  rw [ViveProofs.Optimization.Parameters.Overrides.map] at h
  obtain ⟨w,previous,rfl⟩ := Option.map_eq_some'.mp h
  exact (state.property _ _ previous).trans (state.property.resolve w)

def Redirect {cfg : CFG} (path : Routes cfg) (src dst : Value) :=
  ∀ {pos i}, Symbol path pos i src → Symbol path pos i dst

private theorem send {inputs : List Value} {path : Routes cfg} (norm : Value → Value) (move : ∀ w, Redirect path w (norm w))
    (look : ∀ e, path.enters pc e → ∃ k ∈ inputs, decode col e = norm k ∧ Sends path e i k) :
    ∀ e, path.enters pc e → Sends path e i (decode col e) := by
  intro e arc
  obtain ⟨k,_,eq,got⟩ := look e arc
  rw [eq]
  exact move _ got

private theorem uniform_key {path : Routes cfg} (layout : Layout cfg) (src : Supplied cfg p)
    (norm : Value → Value) (move : ∀ w, Redirect path w (norm w)) (one : p.uniform? norm = some v) :
    Redirect path p.value v := by
  obtain ⟨i,eq,look⟩ := supplied (path:=path) layout src norm
  have current : Names path p.block i v := by
    apply Symbol.common _ (send norm move look)
    intro e arc
    obtain ⟨k,mem,picked,_⟩ := look e arc
    rw [picked,←eq]
    exact uniform _ norm _ one mem
  rw [eq]
  intro pos index prior
  exact .redirect prior current

private theorem shared_key {path : Routes cfg} (layout : Layout cfg) (src : Supplied cfg p) (dst : Supplied cfg q)
    (norm : Value → Value) (move : ∀ w, Redirect path w (norm w)) (same : p.column norm = q.column norm) :
    Redirect path p.value q.value := by
  obtain ⟨i,l,from_⟩ := supplied (path:=path) layout src norm
  obtain ⟨j,r,to_⟩ := supplied (path:=path) layout dst norm
  have pc : p.block = q.block := by simpa only [column_pc] using congrArg Prod.fst same
  rw [←pc] at r to_
  rw [←same] at to_
  have col : Names path p.block i (.param p.block j) :=
    .column _ (send norm move from_) (send norm move to_)
  rw [l,r]
  intro pos index prior
  exact .redirect prior col

theorem justified {path : Routes cfg} (layout : Layout cfg) (ps : Parameters cfg)
    (sub : Derives {} ps.val v w) : Redirect path v w := by
  induction sub with
  | id => exact fun x => x
  | seed hit => simp at hit
  | trans _ _ a b => exact fun x => b (a x)
  | uniform mem f _ choice ih => exact uniform_key layout (ps.property _ mem) f ih choice
  | merge x y f _ same ih => exact shared_key layout (ps.property _ x) (ps.property _ y) f ih same

theorem normalized_key {path : Routes cfg} (layout : Layout cfg) (ps : Parameters cfg) (v : Value) :
    Redirect path v (normalized ps.val v) := by
  unfold normalized
  dsimp only
  split
  · exact fun x => x
  exact justified layout ps ((simplify {} ps.val).resolve v)

theorem renamed {path : Routes cfg} (layout : Layout cfg) (origin : Origins cfg vs)
    (found : vs[pc]![i]? = some v) : Names path pc i v := by
  obtain ⟨ps,read⟩ := origin
  obtain ⟨k,src,rfl⟩ := read _ _ _ found
  exact normalized_key layout ps k (expand layout src)

end ViveProofs.Optimization.Naming.Dynamic
