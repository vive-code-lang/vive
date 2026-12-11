-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Plans
import Vive.Compiler.Package.Native
import Vive.Compiler.Package.Recipes
import ViveProofs.Compiler.ByteLiterals.Intern

/-! Host authority carried all the way into the packed or linked
    declarations of each emitted object and inline C header. -/
namespace ViveProofs.Packages.BodyGrants
open Vive.Core Vive.Compiler.Package

structure Identity (a b : Proc) : Prop where
  name : b.name = a.name
  origin : b.origin = a.origin
  leaf : b.nativeLeaf = a.nativeLeaf

private theorem identity (q : Proc) : Identity q q := ⟨rfl,rfl,rfl⟩

theorem atCalls (p : Optimizer.ImportBody.Sources) (q : CheckedProc) (external : CheckedProc → Bool)
    (table? : CheckedProc → Option WordTable := fun _ => none) :
    Identity q.decl (Optimizer.ImportBody.atCalls p q external table?).1.decl := by
  unfold Optimizer.ImportBody.atCalls
  dsimp only [Id.run,bind,pure]
  repeat' first | exact ⟨rfl,rfl,rfl⟩ | split

theorem localBody (l : Placement) (o : RecipeOptions) (root n : String) :
    Identity l.workers.byName[n]!.decl (Contents.localBody l o root n).decl := by
  unfold Contents.localBody Contents.included
  split
  · exact atCalls _ _ _ _
  · exact identity _

theorem Identity.provider {q r : CheckedProc} (h : Identity q.decl r.decl) :
    Grants.Provider r k ↔ Grants.Provider q k := by
  unfold Grants.Provider
  rw [h.leaf,h.origin]

def Approved (trusted : List String) (q : CheckedProc) := ∀ k, Grants.Provider q k → k ∈ trusted

/-- The selection of SSA signatures on opening the packed declaration
    leaves its lexical and inherited host authority intact. -/
def Admitted (trusted : List String) (b : Body) := ∀ sigs, Approved trusted (b.open sigs)

theorem packed (h : Approved trusted q) : Admitted trusted (Body.pack q) := fun _ => h

variable {l : Placement} {p : Checked} {es : List Export} {trusted : List String}
  {summary : Layout.Summaries} {objects : Layout.Links} {archive : Layout.Names} {closed : Bool}
  {selected : Option Selection} (h : Layout.Derived l p es trusted summary objects archive closed selected)
include h

theorem approved (n : String) : Approved trusted l.workers.byName[n]! := by
  obtain ⟨_,_,src⟩ := h.sources
  rw [Std.HashMap.getElem!_eq_get!_getElem?,src.lookup,Typing.Contracts.indexed]
  cases hit : l.workers.graph.findProc? n with
  | none => exact fun _ no => False.elim no
  | some q =>
    rw [Checked.findProc?_eq] at hit
    exact fun _ m => Grants.Direct.trusted h.grants (List.mem_of_find?_eq_some hit) (.inl m)

theorem boundary (n : String) : Admitted trusted (l.facts.read n).body := by
  cases leaf : suppliedLeaf l.workers.graph.records l.workers.byName[n]!.decl with
  | none =>
    obtain ⟨abi,shape,_,_,ok,_⟩ := h.linked leaf
    rw [shape]
    exact fun _ _ m => ok m
  | some leaf_ =>
    obtain ⟨_,_,installed⟩ := h.facts
    rw [(installed n).installed (by simp [leaf])]
    exact packed (approved h n)

theorem worker (unit : WorkerRecipe.Certificate l o root r u order) :
    ∀ b ∈ r.bodies ++ r.inlineBodies, Admitted trusted b := by
  rw [unit.header,List.append_nil]
  intro b mem
  obtain ⟨n,_,⟨_,rfl⟩|⟨_,rfl⟩⟩ := unit.body.mp mem
  · exact boundary h n
  · apply packed
    exact fun k hit => approved h n k ((localBody _ _ _ _).provider.mp hit)

theorem host (unit : HostRecipe.Certificate l o entry r u) :
    ∀ b ∈ r.bodies ++ r.inlineBodies, Admitted trusted b := by
  intro b mem
  have incl : b ∈ r.inlineBodies → Admitted trusted b := by
    intro mem
    by_cases asks : entry.headerInline
    · obtain ⟨n,_,rfl⟩ := ((unit.header.inlined asks).2 _).mp mem
      unfold HostRecipe.included Placement.headerSource
      split
      · exact boundary h _
      · exact packed (approved h _)
    · have empty : r.inlineBodies = [] := by simpa [HostRecipe.Header,asks] using unit.header
      simp [empty] at mem
  rcases List.mem_append.mp mem with stored|mem
  · have contents := unit.contents
    split at contents
    · obtain ⟨w,order,cert,bodies,_⟩ := contents
      rw [bodies] at stored
      exact worker h cert b (List.mem_append_left _ stored)
    · rw [contents.bodies] at stored
      split at stored
      · exact incl stored
      cases List.mem_singleton.mp stored
      unfold HostRecipe.wrapper
      dsimp only
      split
      · exact boundary h _
      · exact packed (approved h _)
  · exact incl mem

omit h in
/-- The granted origins of every external, indirect, ambient, assembly
    and linked worker in the final bodies come from the host request. -/
theorem all (cert : Plans.Certificate p es trusted o objects archive closed selected out l ws hs) (member : r ∈ out.units) :
    ∀ b ∈ r.bodies ++ r.inlineBodies, Admitted trusted b := by
  cases isHost : r.host
  · obtain ⟨_,_,_,_,unit⟩ := cert.units.internal member isHost
    exact worker cert.layout unit
  · obtain ⟨_,_,_,_,unit⟩ := cert.units.publicEntry member isHost
    exact host cert.layout unit

omit h in
theorem compiled {req : LinkRequest} {units : List Vive.Compiler.Package.Unit}
    (ran : req.compile units = .ok out) (recipe : r ∈ out.units) (stored : b ∈ r.bodies ++ r.inlineBodies)
    (uses : Grants.Provider (b.open sigs) name) : name ∈ req.trusted := by
  obtain ⟨_,_,_,_,_,cert⟩ := Plans.compiled ran
  exact all cert recipe b stored sigs name uses

def image (recipe : Recipe) : Checked :=
  let sigs := SSA.signatures (recipe.bodies.map (·.decl))
  {records := recipe.records, procs := recipe.bodies.map (·.open sigs),
   residentEdits := if recipe.inlineBodies.isEmpty then recipe.residents else []}

omit h in
theorem input {recipe : Recipe} (ran : recipe.prepare naming = .ok (graph,lowered)) :
    graph = ByteLiterals.intern (image recipe) := by
  obtain ⟨_,_,done⟩ := Result.bind_ok ran
  cases done
  rfl

omit h in
theorem names {recipe : Recipe} (ran : recipe.prepare naming = .ok (graph,lowered)) :
    graph.procs.map (·.decl.name) = recipe.bodies.map (·.decl.name) := by
  rw [input ran,Compiler.ByteLiterals.intern_eq]
  simp only [image,List.map_map]
  rfl

omit h in
theorem approved_input {recipe : Recipe} (ran : recipe.prepare naming = .ok (graph,lowered))
    (checked : ∀ b ∈ recipe.bodies, Admitted trusted b) : ∀ q ∈ graph.procs, Approved trusted q := by
  rw [input ran,Compiler.ByteLiterals.intern_eq]
  intro q mem
  obtain ⟨q',hit,rfl⟩ := List.mem_map.mp mem
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp hit
  exact checked b m _

omit h in
/-- The same grant guarantee holds at the input to native lowering
    after body opening and literal interning. -/
theorem prepared {req : LinkRequest} {units : List Vive.Compiler.Package.Unit}
    (ran : req.compile units = .ok out) (recipe : r ∈ out.units)
    (prepared : r.prepare naming = .ok (graph,lowered)) (worker : q ∈ graph.procs)
    (uses : Grants.Provider q name) : name ∈ req.trusted := by
  obtain ⟨_,_,_,_,_,cert⟩ := Plans.compiled ran
  exact approved_input prepared (fun b mem => all cert recipe b (List.mem_append_left _ mem)) _ worker _ uses

end ViveProofs.Packages.BodyGrants
