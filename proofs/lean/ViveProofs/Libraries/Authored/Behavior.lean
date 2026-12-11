-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Instance
import ViveProofs.Divergence
import ViveProofs.Divergence.Stuck
import ViveProofs.Divergence.Instances
import ViveProofs.Surface.Frontend

/-! A calling context may observe a return, a fault, a finite prefix
that cannot advance, or an infinite sequence of steps. A provider
relation may admit several different outcomes for the same request. -/
namespace ViveProofs.Libraries.Authored.Instances
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Correspondence
open ViveProofs.Divergence

inductive Outcome (σ : Type) where
  | result (response : Option (Bool × Slots)) (mem : Memory) (host : σ)
  | blocked | diverges

/-- A provider call is one external action. At a leaf entry, the absence
of a reply blocks the invocation before any Reference instruction. -/
def behavior (p : Checked) (a : CheckedProc) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (args : Slots) (mem : Memory) (host : σ) : Outcome σ → Prop
  | .result out m h => Selection.Response p a policy oracle args mem host out m h
  | .blocked => match a.decl.nativeLeaf with
    | none => CanBlock p policy oracle (frame a args) [] mem host
    | some leaf => ∀ reply final, ¬oracle leaf args mem host reply final
  | .diverges => a.decl.nativeLeaf = none ∧ Diverges p policy oracle ⟨frame a args,[],mem,host⟩

variable {p q : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

private theorem continueForever
    (unfinished : ∀ out m h, ¬Provider.Execution p policy oracle f ks mem host out m h)
    (continues : ¬CanBlock p policy oracle f ks mem host) : Diverges p policy oracle ⟨f,ks,mem,host⟩ := by
  let live := fun x : Configuration σ =>
    (∀ out m h, ¬Provider.Execution p policy oracle x.frame x.stack x.memory x.host out m h) ∧
    ¬CanBlock p policy oracle x.frame x.stack x.memory x.host
  apply Diverges.coinduct (live := live) ⟨unfinished,continues⟩
  rintro ⟨g,ls,m,h⟩ ⟨open_,more⟩
  have step : ∃ n state, Provider.Step p policy oracle g ls m h n state := by
    apply Classical.byContradiction
    intro no
    exact more (.stop (fun n state step => no ⟨n,state,step⟩))
  obtain ⟨n,state,ran⟩ := step
  cases n with
  | stop _ _ => exact (open_ _ _ _ (.stop ran)).elim
  | next g' ls' m' =>
    exact ⟨⟨g',ls',m',state⟩,ran,fun _ _ _ done => open_ _ _ _ (.next ran done),fun stop => more (.next ran stop)⟩

/-- Every invocation has at least one observation, including malformed
initial frames and providers with only some of their replies defined. -/
theorem observed (a : CheckedProc) (args : Slots) (mem : Memory) (host : σ) :
    ∃ o, behavior p a policy oracle args mem host o := by
  by_cases done : ∃ r m h, Provider.Invocation p policy oracle a args mem host r m h
  · obtain ⟨r,m,h,ran⟩ := done
    exact ⟨.result (Link.outcome r) m h,r,ran,rfl⟩
  by_cases stuck : behavior p a policy oracle args mem host .blocked
  · exact ⟨.blocked,stuck⟩
  cases leaf : a.decl.nativeLeaf with
  | none =>
    refine ⟨.diverges,leaf,continueForever ?_ (by simpa only [behavior,leaf] using stuck)⟩
    intro r m h ran
    exact done ⟨r,m,h,by simpa only [Provider.Invocation,leaf] using ran⟩
  | some key =>
    simp only [behavior,leaf] at stuck
    apply False.elim
    apply stuck
    intro out final received
    apply done
    refine ⟨.returned out.ok out.slots,out.mem,final,?_⟩
    simp only [Provider.Invocation,leaf]
    exact ⟨out,received,rfl,rfl⟩

private theorem same
    (answers : ∀ out m h, Selection.Response p a policy oracle args mem host out m h ↔
      Selection.Response q b policy oracle args mem host out m h)
    (leaves : a.decl.nativeLeaf = b.decl.nativeLeaf)
    (blocked : b.decl.nativeLeaf = none → (CanBlock p policy oracle (frame a args) [] mem host ↔
      CanBlock q policy oracle (frame b args) [] mem host))
    (spins : b.decl.nativeLeaf = none → (Diverges p policy oracle ⟨frame a args,[],mem,host⟩ ↔
      Diverges q policy oracle ⟨frame b args,[],mem,host⟩)) :
    behavior p a policy oracle args mem host = behavior q b policy oracle args mem host := by
  funext o
  cases o with
  | result _ _ _ => exact propext (answers _ _ _)
  | blocked =>
    simp only [behavior,leaves]
    cases key : b.decl.nativeLeaf
    · exact propext (blocked key)
    · rfl
  | diverges =>
    simp only [behavior,leaves]
    by_cases local_ : b.decl.nativeLeaf = none
    · rw [spins local_]
    · simp only [local_,false_and]

theorem interpreted (c : Selection.Interpretation src input graph names symbol)
    (source : c.meaning.findProc? symbol = some a) (actual : graph.findProc? symbol = some b) :
    behavior c.meaning a policy oracle args mem host = behavior graph b policy oracle args mem host := by
  obtain ⟨_,_,l,r,body⟩ := c.forward.lookup symbol c.forward.rootMem
  cases Option.some.inj (l.symm.trans source)
  cases Option.some.inj (r.symm.trans actual)
  have valid (local_ : b.decl.nativeLeaf = none) : (graph.findProc? symbol).any (·.decl.nativeLeaf.isNone) := by
    simp only [actual,Option.any_some,local_,Option.isNone_none]
  exact same (fun _ _ _ => c.response_iff source actual) body.header.2.1
    (fun k => aligned_canBlock_iff c.forward c.backward (valid k) source actual)
    (fun k => aligned_iff c.forward c.backward (valid k) source actual)

/-- A validated production selection supplies this result for every
worker in its graph, including private callees and generated keys. -/
theorem workers (t : ViveProofs.Surface.Selected input src catalog root)
    (found : t.graph.findProc? symbol = some proc) :
    ∃ a, t.selection.meaning.findProc? symbol = some a ∧ Selection.Origin t.selection.context a ∧
      ∀ (σ : Type) policy (oracle : Provider.Oracle σ) args mem host,
        behavior t.selection.meaning a policy oracle args mem host = behavior t.graph proc policy oracle args mem host := by
  have both := t.selection_covered found
  obtain ⟨a,_,read,_,_⟩ := t.selection.forward.lookup symbol both.1
  let worker := Selection.Instance.reenter t.selection.toInterpretation both
  exact ⟨a,read,(t.selection.origin read).2,fun _ _ _ _ _ _ => interpreted worker read found⟩

private theorem lockstep (link : Link.Instances.Certificate p q key)
    (src : p.findProc? key.1 = some a) (dst : q.findProc? key.2 = some b) :
    behavior p a policy oracle args mem host = behavior q b policy oracle args mem host :=
  same (fun _ _ _ => by simp only [Selection.Response,link.invocation_iff src dst]) (link.bodies src dst).body.1
    (fun _ => Divergence.Instances.blocked_iff link src dst) (fun _ => Divergence.Instances.diverges_iff link src dst)

variable {c : Selection.Instance.Certificate input graph names request proc}

theorem selected (cert : Selection.Instance.Certificate input graph names request proc)
    (source : cert.model.meaning.findProc? proc.decl.name = some inst) :
    behavior cert.model.meaning inst policy oracle args mem host = behavior graph proc policy oracle args mem host :=
  interpreted cert.model source cert.found

theorem named (proof : Selection.Instance.Named c) (src : input.findProc? c.choice.name = some raw) :
    behavior input raw policy oracle args mem host = behavior graph proc policy oracle args mem host := by
  cases proof with
  | direct link => exact lockstep link src c.found
  | aligned link =>
    obtain ⟨_,_,_,_,middle,_⟩ := c.implementation
    exact (lockstep link src middle).trans (selected c middle)

end ViveProofs.Libraries.Authored.Instances
