-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Locals
import ViveProofs.Diagnostics.Editor.State.Loops
import ViveProofs.Diagnostics.Editor.Execution

/-! Use entries of the ordinary Surface index come from typed binding origins in its root module. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open Vive.Surface (Program CheckedFunction)
open Returned
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

def sites (i : Index) := (i.doc,i.uses)

theorem keeps {f : α → Index → Id (ForInStep Index)} {xs : List α}
    (stay : ∀ a s, sites (f a s).run.value = sites s) : sites (forIn xs start f).run = sites start :=
  State.fixed sites stay xs start

@[simp] theorem noted (i : Index) : sites (i.noteBody raw) = sites i := by
  unfold Index.noteBody
  repeat' first | rfl | split

theorem untouched (d : Document) : sites (surfaceHeader d graph) = sites {doc := d} := by
  unfold surfaceHeader; index_loops
  apply keeps
  rintro ⟨q,m⟩ i
  simp only [Id.run]
  split <;> apply keeps <;> rintro ⟨n,raw⟩ j <;> simp only [Id.run]
  all_goals repeat' first | rfl | exact noted .. | split

def owned (p : Vive.Surface.Program) (f : CheckedFunction) := f ∈ p.checked.functions ∧ f.path = p.graph.modules[0]!.label

def targets (p : Vive.Surface.Program) (d : Document) (pos : Pos) (sym : Symbol) :=
  ∃ f, owned p f ∧ Nonempty (Bound d f pos sym)

theorem members {i : Index} {prog : Vive.Surface.Program} (hit : lookup p sym (i.scalarMembers prog)) :
    lookup p sym i ∨ targets prog i.doc p sym := by
  simp only [Index.scalarMembers,bind,pure,Id.instMonad,Id.run,←Array.forIn_toList] at hit
  generalize at_ : (forIn (Vive.Surface.Driver.scalarSignatureInfos prog).toList i _ : Id Index) = prior at hit
  have same : sites prior = sites i := by
    rw [←at_]
    apply keeps
    intro sig x
    simp only [Id.run]
    split <;> rfl
  obtain ⟨doc,table⟩ := Prod.mk.inj same
  rcases scalarLocals hit with old | ⟨fn,mem,place⟩
  · exact .inl (by rwa [table] at old)
  · refine .inr ⟨fn,?_,doc ▸ place⟩
    simpa [owned] using mem

theorem root (hit : lookup p sym ((surfaceHeader doc graph).scalarMembers prog)) : targets prog doc p sym := by
  obtain ⟨own,table⟩ := Prod.mk.inj (untouched doc (graph := graph))
  rcases members hit with old | from_
  · rw [lookup,table] at old; simp at old
  · rwa [own] at from_

theorem producer (run : Returned (surface d graph provider) u idx v) (hit : lookup p sym idx) :
    ∃ prog, Returned (Vive.Surface.Program.ofGraph graph {providers := provider.toList}) u prog v ∧ targets prog d p sym := by
  unfold surface at run
  simp only [bind_pure,pure_bind] at run
  rcases caught run with run | ⟨_,_,run⟩
  · obtain ⟨prog,_,ok,run⟩ := then_.mp run
    obtain ⟨rfl,rfl⟩ := given.mp run
    exact ⟨prog,ok,root hit⟩
  · cases (given.mp run).1
    have empty := (Prod.mk.inj (untouched d (graph := graph))).2
    simp [lookup,empty] at hit


end Navigation

end ViveProofs.Diagnostics.Editor
