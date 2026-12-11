-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Sources
import Vive.Core.Instantiation

/-! Recover the growth constraints contributed by each candidate call
    before searching concrete procedure instances. -/
namespace Vive.Core.TypeGrowth

def BoundCall (p : Checked) (caller : CheckedProc) (site : Call) (es : List Edge) :=
  ∃ dst, p.findProc? site.1 = some dst ∧ Supplies es caller.decl.name site.1 dst.decl.params site.2

private theorem survives (ok : BoundCall p q c es) (le : es ⊆ more) : BoundCall p q c more := by
  obtain ⟨dst,found,sent⟩ := ok
  exact ⟨dst,found,fun _ m => le (sent m)⟩

private theorem gathered {f : List Edge → α → Result (List Edge)} {P : α → List Edge → Prop}
    {items : List α} (lift_ : ∀ x s t, P x s → s ⊆ t → P x t) (ran : items.foldlM f seed = .ok out)
    (step : ∀ x s t, f s x = .ok t → s ⊆ t ∧ P x t) :
    seed ⊆ out ∧ ∀ x ∈ items, P x out := by
  induction items generalizing seed with
  | nil => cases Except.ok.inj ran; simp
  | cons x xs ih =>
    obtain ⟨t,first,ran⟩ := Result.bind_ok ran
    obtain ⟨sub,here⟩ := step x seed t first
    obtain ⟨next,rest⟩ := ih ran
    exact ⟨fun _ m => next (sub m),List.forall_mem_cons.mpr ⟨lift_ _ _ _ here next,rest⟩⟩

theorem raw (get : Checked.procedure p n = .ok q) : p.findProc? n = some q := by
  unfold Checked.procedure at get
  cases h : p.findProc? n <;> rw [h] at get
  · contradiction
  · cases Except.ok.inj get; rfl

def nativeGraph (p : Checked) := p.nativeEdges.toOption.getD []

theorem extracted (ok : finiteNativeInstantiations p = .ok ()) :
    p.nativeEdges = .ok (nativeGraph p) ∧ check (nativeGraph p) = .ok () := by
  obtain ⟨edges,read_,ran⟩ := Result.bind_ok ok
  simpa [nativeGraph,read_,Except.toOption] using ran

def recipes (p : Checked) (c : Call) := c :: alternatives (routes p) c

def Covered (p : Checked) (q : CheckedProc) (raw : Call) (es : List Edge) :=
  ∀ c ∈ recipes p raw, BoundCall p q c es

def Collected (p : Checked) (q : CheckedProc) (es : List Edge) :=
  ∃ sites, q.callSites = .ok sites ∧ ∀ c ∈ sites, Covered p q c es

def Complete (p : Checked) (es : List Edge) := ∀ q ∈ p.procs, Collected p q es

private theorem preserved (all : Covered p q c es) (le : es ⊆ more) : Covered p q c more :=
  fun t m => survives (all t m) le

private theorem extended (all : Collected p q es) (le : es ⊆ more) : Collected p q more := by
  obtain ⟨cs,read_,sites⟩ := all
  exact ⟨cs,read_,fun t m => preserved (sites t m) le⟩

/-- Every recipe emitted by the collector has a checked callee and
    contributes all of its parameter arcs to the checked graph. -/
theorem collected {p : Checked} (ok : p.nativeEdges = .ok es) : Complete p es := by
  unfold Checked.nativeEdges at ok
  refine (gathered (P := Collected p) (fun _ _ _ => extended) ok ?_).2
  intro q prior out h
  obtain ⟨sites,source,h⟩ := Result.bind_ok h
  have hit : prior ⊆ out ∧ ∀ x ∈ sites, Covered p q x out := by
    refine gathered (P := Covered p q) (fun _ _ _ => preserved) h ?_
    intro site before after step
    have all : (recipes p site).foldlM (addCall p.instanceReader q.decl.name) before = .ok after := by
      simp only [recipes,List.foldlM_cons]
      cases more : alternatives (routes p) site <;> simpa [more] using step
    refine gathered (P := BoundCall p q) (fun _ _ _ => survives) all ?_
    intro c s t read_
    obtain ⟨dst,found,done⟩ := Result.bind_ok read_
    cases Except.ok.inj done
    exact ⟨retains ..,dst,raw found,supplies ..⟩
  exact ⟨hit.1,sites,source,hit.2⟩

theorem owner {p : Checked} (hit : p.findProc? name = some q) : q ∈ p.procs ∧ q.decl.name = name := by
  rw [Checked.findProc?_eq] at hit
  exact ⟨List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩

end Vive.Core.TypeGrowth
