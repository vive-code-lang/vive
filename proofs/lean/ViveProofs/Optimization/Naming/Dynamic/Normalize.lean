-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Expand
import ViveProofs.Optimization.Parameters.Incoming
import Vive.Core.SSA.Saved

/-! Every simplifier alias preserves the symbolic location of its source value. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
open Substitution (Derives Explains)

theorem simplify (initial : Substitution) (ps : Array Parameter) : Explains initial ps (initial.simplify ps) := by
  unfold Substitution.simplify
  split
  · exact fun _ _ h => .seed h
  exact (initial.sweep ps).compress.property

def Redirect {cfg : CFG} (path : Routes cfg) (src dst : Value) :=
  ∀ {pos i}, Symbol path pos i src → Symbol path pos i dst

private theorem value {p : Parameter} (large : 2 < p.arity) :
    p.onEdge e = (p.overrides[e]?).getD p.common := by
  simp [Parameter.onEdge,Nat.not_le_of_gt large,Std.HashMap.getD_eq_getD_getElem?]

private theorem folded (f : α → Bool) (xs : List α) (b : Bool) :
    xs.foldl (fun ok x => ok && f x) b = (b && xs.all f) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih,Bool.and_assoc]

private theorem checks {p q : Parameter} (a : 2 < p.arity) (b : 2 < q.arity) (good : p.agreesOnOverrides q norm)
    (hit : p.overrides[e]? = some v) : norm (p.onEdge e) = norm (q.onEdge e) := by
  rw [Parameter.agreesOnOverrides,Std.HashMap.fold_eq_foldl_toList,folded,Bool.true_and] at good
  rw [value a,hit,Option.getD_some,Parameter.onEdge,if_neg (Nat.not_le_of_gt b)]
  exact eq_of_beq (List.all_eq_true.mp good (e,v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit))

private theorem agrees {p q : Parameter} (h : p.agrees q norm) :
    p.block = q.block ∧ ∀ e ∈ p.edges, norm (p.onEdge e) = norm (q.onEdge e) := by
  obtain ⟨pc,ok⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨eq_of_beq pc,fun e mem => ?_⟩
  split at ok
  · rename_i same
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at same
    obtain ⟨⟨a,b⟩,defaults⟩ := same
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    cases src : p.overrides[e]? with
    | some _ => exact checks a b left src
    | none =>
      cases dst : q.overrides[e]? with
      | some _ => exact (checks b a right dst).symm
      | none => simpa only [value a,value b,src,dst,Option.getD_none] using defaults.elim (congrArg norm) id
  exact eq_of_beq (List.all_eq_true.mp ok e mem)

open ViveProofs.Optimization.Parameters (join shape inputs lookup) in
private theorem supplied {path : Routes cfg} (layout : Layout cfg) (src : Supplied cfg p) :
    ∃ i, p.value = .param p.block i ∧ ∀ e, path.enters p.block e →
      e ∈ p.edges ∧ p.onEdge e ∈ p.inputs ∧ Sends path e i (p.onEdge e) := by
  cases src with
  | pack pc i rs order origins =>
    let p := join (.param pc i) rs
    obtain ⟨tag,_,keys⟩ := shape (.param pc i) (rs.map Prod.fst) rs.length rs
    change p.value = _ at tag
    change p.edges = _ at keys
    have site : p.block = pc := by simp [Parameter.block,tag]
    refine ⟨i,?_,?_⟩
    · change p.value = .param p.block i; rw [site,tag]
    intro e arc
    change path.enters p.block e at arc
    rw [site] at arc
    have mem : e ∈ rs.map Prod.fst := by rw [order]; exact List.mem_reverse.mpr (path.listed arc)
    obtain ⟨⟨_,k⟩,m,rfl⟩ := List.mem_map.mp mem
    have picked := lookup (key:=.param pc i) m
    exact ⟨keys.symm ▸ mem,(inputs rs).mpr (List.mem_map_of_mem (f:=Prod.snd) picked),
      expand_input layout (origins _ _ picked)⟩

private theorem uniform_key {path : Routes cfg} (layout : Layout cfg) (src : Supplied cfg p)
    (norm : Value → Value) (move : ∀ w, Redirect path w (norm w)) (one : p.uniform? norm = some v) :
    Redirect path p.value v := by
  obtain ⟨i,eq,source⟩ := supplied (path:=path) layout src
  have current : Names path p.block i v := by
    apply Symbol.common (fun e => norm (p.onEdge e)) (fun e arc => move _ (source e arc).2.2)
    intro e arc
    rw [←eq]
    rw [Parameter.uniform_common] at one
    exact common one (source e arc).2.1
  rw [eq]
  intro _ _ prior
  exact .redirect prior current

private theorem shared_key {path : Routes cfg} (layout : Layout cfg) (src : Supplied cfg p) (dst : Supplied cfg q)
    (norm : Value → Value) (move : ∀ w, Redirect path w (norm w)) (same : p.agrees q norm) :
    Redirect path p.value q.value := by
  obtain ⟨i,l,from_⟩ := supplied (path:=path) layout src
  obtain ⟨j,r,to_⟩ := supplied (path:=path) layout dst
  obtain ⟨pc,edges⟩ := agrees same
  rw [←pc] at r to_
  have col : Names path p.block i (.param p.block j) := by
    apply Symbol.column (fun e => norm (p.onEdge e)) (fun e arc => move _ (from_ e arc).2.2)
    intro e arc
    rw [edges e (from_ e arc).1]
    exact move _ (to_ e arc).2.2
  rw [l,r]
  intro _ _ prior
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
    Redirect path v (normalized ps.val v) :=
  justified layout ps ((simplify {} ps.val).resolveParameter v)

theorem renamed {path : Routes cfg} (layout : Layout cfg) (origin : Origins cfg vs)
    (found : vs[pc]![i]? = some v) : Names path pc i v := by
  obtain ⟨ps,read⟩ := origin
  obtain ⟨k,src,rfl⟩ := read _ _ _ found
  exact normalized_key layout ps k (expand layout src)

end ViveProofs.Optimization.Naming.Dynamic
