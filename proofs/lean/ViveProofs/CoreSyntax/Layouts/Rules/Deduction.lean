-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Rules.Calls
import ViveProofs.CoreSyntax.Layouts.Rules.Hints
import ViveProofs.CoreSyntax.Layouts.Inference.Closure

/-! Inference of bare physical types as a judgment on the supplied
    source modules. Every inferred type has a finite derivation.
    Consistent derivations characterize the result exactly. -/
namespace ViveProofs.CoreSyntax.Layouts.Rules
open Vive.Frontend.Layouts
open Vive.Source (Module)
open Inference (Known Slice)

def Seed (ms : List Module) (j : Job) := Index.Annotated ms j.1 j.2 ∨ Occurs ms (Hint ms) j

def Transferable (ms : List Module) (ty : String) :=
  ty ∈ ["word","owner","bool","str"] ∨ Index.Host ms ty ∨ ∃ t, Slice ty t

def Step (ms : List Module) (src dst : Job) :=
  (Occurs ms ReadElement (src.1,dst.1) ∧ Slice src.2 dst.2) ∨
    (Transferable ms src.2 ∧ Neighbor ms src.1 dst.1 ∧ dst.2 = src.2)

inductive Deduces (ms : List Module) : Job → Prop where
  | evidence (seed : Seed ms j) : Deduces ms j
  | follows (prior : Deduces ms src) (use : Step ms src dst) : Deduces ms dst

def Consistent (ms : List Module) := ∀ k t u, Deduces ms (k,t) → Deduces ms (k,u) → t = u

theorem initial_source (s : Known (constraints ms).initial job) : Seed ms job := by
  obtain ⟨key,ty⟩ := job
  unfold Known at s
  rw [initial_eq] at s
  cases h : (catalog ms).signatures[key]? with
  | some t =>
    rw [h] at s
    exact .inl (Index.signatures_grounded (h.trans s))
  | none =>
    rw [h] at s
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp s
    exact .inr (hints_iff.mp (by rw [eq]; simp))

theorem represented (s : Seed ms (key,ty)) : ∃ u, Known (constraints ms).initial (key,u) := by
  simp only [Known,initial_eq]
  cases h : (catalog ms).signatures[key]? with
  | some t => exact ⟨t,rfl⟩
  | none =>
    rcases s with sig | op
    · obtain ⟨u,has⟩ := Index.signatures_available sig
      rw [h] at has
      contradiction
    · apply Option.isSome_iff_exists.mp
      apply List.lookup_isSome_iff.mpr
      exact ⟨_,hints_iff.mpr op,by simp⟩

theorem seed_iff (ok : Consistent ms) : Known (constraints ms).initial j ↔ Seed ms j := by
  constructor
  · exact initial_source
  · intro s
    obtain ⟨key,ty⟩ := j
    obtain ⟨u,h⟩ := represented s
    rw [ok key ty u (.evidence s) (.evidence (initial_source h))]
    exact h

theorem step_iff : Inference.Flow (constraints ms).graph src dst ↔ Step ms src dst := by
  have host (ty) : ty ∈ (constraints ms).graph.hostNames ↔ Index.Host ms ty := by
    rw [hosts_eq]
    exact Index.host_iff
  change ((Edge _ _ _ ∧ _) ∨ (Inference.Carry _ _ ∧ Edge _ _ _ ∧ _)) ↔ _
  simp only [reads_iff,neighbor_iff,Inference.Carry,host,Step,Transferable]

theorem from_graph (h : Inference.Derives (constraints ms).graph (constraints ms).initial j) : Deduces ms j := by
  induction h with
  | declared h => exact .evidence (initial_source h)
  | next _ edge ih => exact .follows ih (step_iff.mp edge)

theorem derivation_iff (ok : Consistent ms) :
    Inference.Derives (constraints ms).graph (constraints ms).initial j ↔ Deduces ms j := by
  constructor
  · exact from_graph
  · intro h
    induction h with
    | evidence s => exact .declared ((seed_iff ok).mpr s)
    | follows _ use ih => exact .next ih (step_iff.mpr use)

theorem Consistent.graph (h : Consistent ms) : Inference.Coherent (constraints ms).graph (constraints ms).initial :=
  fun k t u x y => h k t u (from_graph x) (from_graph y)

theorem deduced (found : (collectFacts ms)[key]? = some ty) : Deduces ms (key,ty) :=
  from_graph ((Inference.close_spec ..).sound _ found)

theorem collect_iff (ok : Consistent ms) : (collectFacts ms)[key]? = some ty ↔ Deduces ms (key,ty) :=
  (Inference.close_iff ok.graph).trans (derivation_iff ok)

def Connected (ms : List Module) (x y : SlotId) := Occurs ms ReadElement (x,y) ∨ Neighbor ms x y

def Isolated (ms : List Module) (component : SlotId → Prop) :=
  ∀ x y, Connected ms x y → component y → component x

def Ungrounded (ms : List Module) (component : SlotId → Prop) :=
  ∀ x t, component x → ¬Seed ms (x,t)

theorem ungrounded (closed : Isolated ms component) (bare : Ungrounded ms component) (m : component key) :
    (collectFacts ms)[key]? = none := by
  have impossible (j) (d : Deduces ms j) : ¬component j.1 := by
    induction d with
    | evidence s => exact fun mem => bare _ _ mem s
    | follows _ edge ih =>
      intro mem
      apply ih
      apply closed _ _ _ mem
      exact edge.imp And.left (fun e => e.2.1)
  cases h : (collectFacts ms)[key]? with
  | none => rfl
  | some _ => exact False.elim (impossible _ (deduced h) m)

end ViveProofs.CoreSyntax.Layouts.Rules

