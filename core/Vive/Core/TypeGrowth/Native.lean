-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Sources
import Vive.Core.Instantiation

/-! Recover the growth constraints contributed by each direct call
    before searching concrete procedure instances. -/
namespace Vive.Core.TypeGrowth

abbrev Call := String × List Ty

def BoundCall (p : Checked) (caller : CheckedProc) (site : Call) (es : List Edge) :=
  ∃ dst, p.findProc? site.1 = some dst ∧ Supplies es caller.decl.name site.1 dst.decl.params site.2

def Collected (p : Checked) (caller : CheckedProc) (es : List Edge) :=
  ∃ sites, caller.callSites = .ok sites ∧ ∀ c ∈ sites, BoundCall p caller c es

def Complete (p : Checked) (es : List Edge) := ∀ caller ∈ p.procs, Collected p caller es

private theorem survives (ok : BoundCall p q c es) (le : es ⊆ more) : BoundCall p q c more := by
  obtain ⟨dst,found,sent⟩ := ok
  exact ⟨dst,found,fun _ m => le (sent m)⟩

private theorem extended (ok : Collected p q es) (le : es ⊆ more) : Collected p q more := by
  obtain ⟨sites,hit,every⟩ := ok
  exact ⟨sites,hit,fun c m => survives (every c m) le⟩

private theorem gathered {f : α → List Edge → Result (ForInStep (List Edge))} {P : α → List Edge → Prop}
    {items : List α} (lift_ : ∀ x s t, P x s → s ⊆ t → P x t) (ran : forIn items seed f = .ok out)
    (step : ∀ x s b, f x s = .ok b → ∃ t, b = .yield t ∧ s ⊆ t ∧ P x t) :
    seed ⊆ out ∧ ∀ x ∈ items, P x out := by
  induction items generalizing seed with
  | nil => cases Except.ok.inj ran; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨b,first,ran⟩ := Result.bind_ok ran
    obtain ⟨t,rfl,sub,here⟩ := step x seed b first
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

theorem collected_direct {p : Checked} (plain : p.methods = []) (ok : p.nativeEdges = .ok es) : Complete p es := by
  simp only [Checked.nativeEdges,plain,List.filter_nil,List.lookup_nil,pure_bind,bind_pure] at ok
  refine (gathered (P := Collected p) (fun _ _ _ => extended) ok ?_).2
  intro q prior b h
  obtain ⟨sites,source,h⟩ := Result.bind_ok h
  obtain ⟨t,all,h⟩ := Result.bind_ok h
  cases Except.ok.inj h
  have hit : prior ⊆ t ∧ ∀ x ∈ sites, BoundCall p q x t := by
    refine gathered (P := BoundCall p q) (fun _ _ _ => survives) all ?_
    intro ⟨n,args⟩ before b done
    obtain ⟨dst,found,done⟩ := Result.bind_ok done
    cases Except.ok.inj done
    exact ⟨_,rfl,retains ..,dst,raw found,supplies ..⟩
  exact ⟨t,rfl,hit.1,sites,source,hit.2⟩

def sites (p : Checked) := p.procs.flatMap fun q => q.callSites.toOption.getD []
def templates (p : Checked) := (sites p).flatMap Prod.snd

theorem listed (at_ : q ∈ p.procs) (calls : CheckedProc.callSites q = .ok found) (m : c ∈ found) :
    c ∈ sites p :=
  List.mem_flatMap.mpr ⟨q,at_,by simpa [calls,Except.toOption] using m⟩

theorem owner {p : Checked} (hit : p.findProc? name = some q) : q ∈ p.procs ∧ q.decl.name = name := by
  rw [Checked.findProc?_eq] at hit
  exact ⟨List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩

theorem children {p : Checked} (plain : p.methods = []) (read_ : p.findProc? x.name = some q)
    (seen : CheckedProc.callSites q = .ok cs) :
    p.methodCallees x = .ok (ProcInstance.atSites cs (q.decl.params.zip x.types)) := by
  simp only [Checked.methodCallees,read_,CheckedProc.calleesAt,seen,Checked.selectCallees,plain,bind,Except.bind]; rfl

end Vive.Core.TypeGrowth
