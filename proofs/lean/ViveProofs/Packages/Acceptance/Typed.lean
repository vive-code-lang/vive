-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Acceptance
import ViveProofs.Packages.Records.Bounds

/-! For checked nominal declarations, recursive type discovery is
    finite. Each retained body must resolve all of its type names,
    bind its opaque values and keep them out of inline fields. -/
namespace ViveProofs.Packages.Acceptance.Typed
open Vive.Core Vive.Compiler.Package
open Typing.Nominals (Admitted)
open Native.Layout (Required Declared)
open WorkerRecipe (types)

def Bodies (rs : List Record) (used : Body → Prop) := ∀ b, used b → Declared rs (types [b])

def Internal (l : Placement) (o : RecipeOptions) (n : String) := Bodies l.workers.graph.records (Stored l o n)

def Public (l : Placement) (o : RecipeOptions) (e : Export) :=
  if l.hostDefinition e then Internal l o (HostRecipe.root l e)
  else (e.headerInline → ∀ n, HostRecipe.Needed l e n → HostRecipe.Stateless l e n) ∧
    Bodies l.workers.graph.records (Wrapped l e)

def Ready (l : Placement) (exports : List Export) (o : RecipeOptions) :=
  (∀ n ∈ l.entries, Internal l o n) ∧ (∀ e ∈ l.hosts exports, Public l o e) ∧ Symbols l exports

private theorem one (use_ : Required rs (types bs) t) : ∃ b ∈ bs, Required rs (types [b]) t := by
  induction use_ with
  | root h =>
    obtain ⟨b,m,ty⟩ := List.mem_flatMap.mp h
    exact ⟨b,m,.root (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,ty⟩)⟩
  | child _ edge ih =>
    obtain ⟨b,m,sub⟩ := ih
    exact ⟨b,m,.child sub edge⟩

private theorem every (m : b ∈ bs) (use_ : Required rs (types [b]) t) : Required rs (types bs) t := by
  induction use_ with
  | root h =>
    simp only [types,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
    exact .root (List.mem_flatMap.mpr ⟨_,m,h⟩)
  | child _ edge ih => exact .child ih edge

theorem bodies {bs : List Body} (h : Admitted g.records) (rows : ∀ b, b ∈ bs ↔ uses b) :
    Storage g uses ↔ Bodies g.records uses := by
  rw [←storage rows]
  have resolved : (∃ rs, recordsFor g (types bs) = .ok rs) ↔ Declared g.records (types bs) := by
    simp [Records.computed,Native.Layout.declared h]
  rw [resolved]
  constructor
  · exact fun ok b m _ src => ok _ (every ((rows b).mpr m) src)
  · intro ok t src
    obtain ⟨b,m,read⟩ := one src
    exact ok b ((rows b).mp m) t read

variable {l : Placement} {entry : Export} {o : RecipeOptions} {name : String}

theorem internal (ok : Admitted l.workers.graph.records) : Worker l o name ↔ Internal l o name := by
  obtain ⟨_,scan⟩ := Contents.finishes l o (WorkerRecipe.copies l o name) (WorkerRecipe.examined l o name) name
  exact bodies ok (stored scan)

theorem exposed (layout : Layout.Derived l p entries trust sums objects saved mode sel)
    (ok : Admitted l.workers.graph.records) : Host l o entry ↔ Public l o entry := by
  unfold Host Public
  split
  · exact internal ok
  have header : (entry.headerInline → ∀ n, HostRecipe.Needed l entry n → HostRecipe.Stateless l entry n) ↔ Header l entry := by
    simp only [Header,HostRecipe.eligible_iff layout]
  rw [Wrapper,header]
  by_cases yes : Header l entry
  · obtain ⟨_,found⟩ := HostRecipe.admissible.mpr yes
    rw [bodies ok (wrapped found)]
  · simp [yes]

theorem selected (layout : Layout.Derived l p entries trust sums objects saved mode sel)
    (source_ : Admitted p.records ∨ l.workers.named ≠ []) : Admitted l.workers.graph.records := by
  obtain ⟨_,_,basis⟩ := layout.sources
  rw [basis.renamed]
  rcases Records.selection basis.selected with ⟨same,plain⟩|checks
  · have orig := source_.resolve_right (fun h => h plain)
    exact same.symm ▸ orig
  · exact checks.growth

theorem compile {req : LinkRequest} (merged : link units = .ok p) (plan_ : Receipts.before req units = .ok l)
    (source_ : Admitted p.records ∨ l.workers.named ≠ []) :
    (∃ out, req.compile units = .ok out) ↔ Ready l req.exports (req.options units) := by
  rw [planned plan_]
  unfold Receipts.before at plan_
  rw [merged] at plan_
  have layout := Layout.derived plan_
  have ok := selected layout source_
  simp only [Acceptance.Ready,Ready,internal ok,exposed layout ok]

end ViveProofs.Packages.Acceptance.Typed
