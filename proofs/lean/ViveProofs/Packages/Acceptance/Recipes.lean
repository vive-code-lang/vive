-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Records

/-! A worker recipe needs a finite representation of its transitive
    slot types. A wrapper also checks the stateless form of any
    requested header-inline callees before collecting their types. -/
namespace ViveProofs.Packages.Acceptance
open Vive.Core Vive.Compiler.Package
open Native.Layout (Represented Child)

def Storage (p : Checked) (uses : Body → Prop) :=
  ∃ types : List Ty, (∀ b, uses b → ∀ s ∈ b.decl.slots, s.ty ∈ types) ∧
    ∀ t ∈ types, Represented p.records t ∧ ∀ u, Child p.records t u → u ∈ types

def Stored (l : Placement) (o : RecipeOptions) (n : String) (b : Body) :=
  ∃ k, WorkerRecipe.Needed l o n k ∧ (WorkerRecipe.part l o n k).body = b

def Worker (l : Placement) (o : RecipeOptions) (n : String) := Storage l.workers.graph (Stored l o n)

def Wrapped (l : Placement) (e : Export) (b : Body) :=
  b = HostRecipe.wrapper l e ∨ (e.headerInline ∧ ∃ n, HostRecipe.Needed l e n ∧ HostRecipe.included l e n = b)

def Header (l : Placement) (e : Export) := e.headerInline → ∀ n, HostRecipe.Needed l e n → HostRecipe.Eligible l e n

def Wrapper (l : Placement) (e : Export) := Header l e ∧ Storage l.workers.graph (Wrapped l e)

def Host (l : Placement) (o : RecipeOptions) (e : Export) :=
  if l.hostDefinition e then Worker l o (HostRecipe.root l e) else Wrapper l e

theorem storage (requests : ∀ b, b ∈ bs ↔ bodies b) :
    (∃ rs, recordsFor g (WorkerRecipe.types bs) = .ok rs) ↔ Storage g bodies := by
  have cond (ts : List Ty) : WorkerRecipe.types bs ⊆ ts ↔ ∀ b, bodies b → ∀ s ∈ b.decl.slots, s.ty ∈ ts := by
    constructor
    · intro h b m s chosen
      exact h (List.mem_flatMap.mpr ⟨b,(requests _).mpr m,List.mem_map.mpr ⟨s,chosen,rfl⟩⟩)
    · intro h t ht
      obtain ⟨b,m,occ⟩ := List.mem_flatMap.mp ht
      obtain ⟨s,chosen,rfl⟩ := List.mem_map.mp occ
      exact h b ((requests _).mp m) s chosen
  simp [Records.computed,Native.Layout.resolved_iff,Storage,cond]

private theorem made {action : Result α} {f : α → β} :
    (∃ b, (action >>= fun a => pure (f a)) = .ok b) ↔ ∃ a, action = .ok a := by
  cases action <;> simp [pure,Except.pure,bind,Except.bind]

private theorem after {source : Result α} {rest : α → Result β} (ran : source = .ok a) :
    (∃ b, (source >>= rest) = .ok b) ↔ ∃ b, rest a = .ok b := by rw [ran]; rfl

variable {l : Placement} {o : RecipeOptions} {n : String} {e : Export}

theorem stored (scan : l.gather o (WorkerRecipe.copies l o n) (WorkerRecipe.examined l o n) n = .ok d) :
    ∀ b, b ∈ d.value.bodies.toList ↔ Stored l o n b := by
  obtain ⟨order,needed,_,loaded⟩ := Contents.gathered scan
  intro b
  simp only [loaded.bodies,List.map_map,List.mem_map,needed.exact,Stored]
  rfl

theorem worker_iff : (∃ row, buildWorker l o n = .ok row) ↔ Worker l o n := by
  obtain ⟨d,scan⟩ := Contents.finishes l o (WorkerRecipe.copies l o n) (WorkerRecipe.examined l o n) n
  have choice := storage (g := l.workers.graph) (stored scan)
  unfold buildWorker workerFrom
  unfold WorkerRecipe.copies WorkerRecipe.examined at scan
  obtain ⟨names,closed⟩ := Contents.bounded l.workers.byName l.dependencies d.value.tables
    (fun n => l.dependencies l.workers.byName[n]!) (fun _ _ h => h)
  have read : l.initializerNames d.value.tables = .ok names := by rw [WorkerRecipe.tableNames]; exact closed
  rw [after scan]
  dsimp only
  simp only [read,show (.ok names : Result _) = pure names from rfl,pure_bind]
  rw [made]
  exact choice

theorem wrapped (ran : l.inlineBodies e = .ok bs) :
    ∀ b, b ∈ HostRecipe.wrapper l e :: bs ↔ Wrapped l e b := by
  have ok := HostRecipe.header_iff.mp ran
  intro b
  cases emit : e.headerInline
  · simp [HostRecipe.Header,emit] at ok
    simp [Wrapped,ok,emit]
  · simp only [Wrapped,List.mem_cons,emit,true_and,(ok.inlined emit).2]

private theorem base : (if !l.boundaries.contains (l.workers.exportRoot e)
    then Body.pack l.workers.byName[l.workers.exportRoot e]! else (l.facts.read (l.workers.exportRoot e)).body) =
    HostRecipe.wrapper l e := by
  unfold HostRecipe.wrapper HostRecipe.root HostRecipe.body HostRecipe.procedure
  dsimp only
  cases l.boundaries.contains (l.workers.exportRoot e) <;> rfl

private theorem bodies (ran : l.inlineBodies e = .ok bs) :
    ∀ b, b ∈ (if !l.boundaries.contains (HostRecipe.root l e) && e.headerInline then bs
              else HostRecipe.wrapper l e :: bs) ↔ Wrapped l e b := by
  intro b
  by_cases owns : (!l.boundaries.contains (HostRecipe.root l e) && e.headerInline) = true
  · have nh : l.boundaries.contains (HostRecipe.root l e) = false ∧ e.headerInline = true := by simpa using owns
    have member : HostRecipe.wrapper l e ∈ bs := by
      apply (((HostRecipe.header_iff.mp ran).inlined nh.2).2 _).mpr
      refine ⟨HostRecipe.root l e, .root (by simp), ?_⟩
      simp [HostRecipe.wrapper, HostRecipe.included, Placement.headerSource, Placement.headerLink, nh.1,
        HostRecipe.body, HostRecipe.procedure]
    rw [if_pos owns, ← wrapped ran b]
    simp only [List.mem_append, List.mem_cons, or_self]
    exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ member) id⟩
  · rw [if_neg owns]
    exact wrapped ran b

private theorem ready (ran : l.inlineBodies e = .ok bs) :
    (∃ row, buildWrapper l o e = .ok row) ↔ Storage l.workers.graph (Wrapped l e) := by
  have cond := storage (g := l.workers.graph) (bodies ran)
  unfold buildWrapper
  rw [after ran,made,base]
  exact cond

theorem wrapper_iff : (∃ row, buildWrapper l o e = .ok row) ↔ Wrapper l e := by
  constructor
  · rintro ⟨r,ran⟩
    obtain ⟨bs,yes,_⟩ := Result.bind_ok ran
    exact ⟨HostRecipe.admissible.mp ⟨bs,yes⟩,(ready yes).mp ⟨r,ran⟩⟩
  · rintro ⟨header,shape⟩
    obtain ⟨bs,ran⟩ := HostRecipe.admissible.mpr header
    exact (ready ran).mpr shape

theorem host_iff : (∃ row, buildHost l o e = .ok row) ↔ Host l o e := by
  unfold buildHost hostFrom Host
  cases l.hostDefinition e <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,bind_pure,pure_bind]
  · exact wrapper_iff
  · rw [made]
    exact worker_iff

end ViveProofs.Packages.Acceptance
