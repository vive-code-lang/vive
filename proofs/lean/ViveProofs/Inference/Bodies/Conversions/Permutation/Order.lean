-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Permutation.Uniform
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Frontend

/-! Permuting declarations preserves raw and selected
    families, including the early contract policy.
    The worklist and the first shared solve produce
    exactly the same known and open positions. -/
namespace ViveProofs.Inference.Bodies.Conversions.Permutation
open Vive.Surface Vive.Surface.Elaboration Unification

open DiscoveryRules (Plain early late Accepts)
open Setup (Computes)
open Headers (Schema specification LegalHeaders)
open Checking (Scalars)
open Replacements (AnnotatedViews)

variable {xs ys : Array Work} {s : Schema}

theorem early_same (h : Members xs.toList ys.toList) : early s xs = early s ys :=
  congrArg Groups.Required (raw_same h)

theorem late_same (h : Members xs.toList ys.toList) : late s xs = late s ys :=
  congrArg Groups.Required (typed_same h regular)

theorem interpretations (h : Members xs.toList ys.toList) : Groups.Typing s xs ans = Groups.Typing s ys ans :=
  typed_same h regular

theorem valid_same (h : Members xs.toList ys.toList) : Groups.valid s xs ans ↔ Groups.valid s ys ans :=
  admissible_same h regular

theorem tables (same : Members xs.toList ys.toList) (a : Groups.Exact s xs ans m) (b : Groups.Exact s ys ans n) :
    Output.ofEnv m.types = Output.ofEnv n.types := by
  apply (b.table _).mp
  rw [←interpretations same]
  exact (a.table _).mpr rfl

variable (perm : xs.toList.Perm ys.toList)
include perm

theorem members : Members xs.toList ys.toList := fun _ => perm.mem_iff

theorem mem : ∀ a, a ∈ xs ↔ a ∈ ys := fun _ => Array.mem_toList.symm.trans (perm.mem_iff.trans Array.mem_toList)

theorem plain (src : Plain s xs) : Plain s ys :=
  ⟨⟨⟨src.1.written,fun a m => src.1.bodies a ((mem perm a).mpr m)⟩,(perm.map _).nodup_iff.mp src.1.distinct⟩,
    fun a m => src.2 a (perm.mem_iff.mpr m)⟩

theorem accepted (ok : Accepts s xs ext) : Accepts s ys ext := by
  have keys (key : Work → String) := (perm.map key).nodup_iff
  have names : LegalHeaders ys s.env ext := by simpa only [LegalHeaders,mem perm,keys] using ok.1
  have h := members perm
  refine ⟨names,?_,(valid_same h).mp ok.2.2⟩
  simpa only [Checking.Policies,early_same h,mem perm] using ok.2.1

theorem reorders (p : Plain (specification xs env ts) xs) (scalar : Scalars env) (views : AnnotatedViews xs)
    (ok : Computes xs env ext ts rows z) :
    ∃ rows' out, Computes ys env ext ts rows' out ∧ Headers.readPosition z = Headers.readPosition out := by
  have plan := Headers.specification_same (env := env) (ts := ts) p.1.distinct.unique (mem perm)
  have other : Plain (specification ys env ts) ys := plan ▸ plain perm p
  have vs : AnnotatedViews ys := fun a hit => views a ((mem perm a).mpr hit)
  have source := accepted perm (DiscoveryRules.sound p ok)
  rw [plan] at source
  obtain ⟨next,q,h,eq⟩ := DiscoveryRules.complete other scalar vs source
  refine ⟨next,q,h,Headers.read_eq ?_⟩
  intro a t
  change Setup.Known z a t ↔ Setup.Known q a t
  rw [DiscoveryRules.shared_position p ok,eq,late_same (members perm),plan]

theorem decision (p : Plain (specification xs env ts) xs) (scalar : Scalars env) (views : AnnotatedViews xs) :
    (∃ rows z, Computes xs env ext ts rows z) ↔ (∃ rows z, Computes ys env ext ts rows z) := by
  have eq := Headers.specification_same (env := env) (ts := ts) p.1.distinct.unique (mem perm)
  have other : Plain (specification ys env ts) ys := eq ▸ plain perm p
  have vs : AnnotatedViews ys := fun a hit => views a ((mem perm a).mpr hit)
  rw [DiscoveryRules.decision p scalar views,DiscoveryRules.decision other scalar vs,←eq]
  exact ⟨accepted perm,accepted perm.symm⟩

end ViveProofs.Inference.Bodies.Conversions.Permutation
