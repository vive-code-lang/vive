-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Paths

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Vive.Analysis.Reachable
variable {c : Context} {plan : CallFrame.Plan} {path : Paths c}

private def Receives (c : Context) (plan : CallFrame.Plan) (d : Need) (xs : List Parent) (deps : List Need) :=
  ∀ a ∈ xs, Explains c plan a.1 a.2 d deps

private theorem Explains.weaken (h : Explains c plan pc exit d deps) (sub : ∀ v ∈ deps, v ∈ ds) :
    Explains c plan pc exit d ds := fun _ _ has => h _ _ (has.weaken sub)

private def collect (c : Context) (plan : CallFrame.Plan) (d : Need) (via : List Parent) :
    Except String {deps // Receives c plan d via deps} :=
  match via with
  | [] => .ok ⟨[],by simp [Receives]⟩
  | (pc,exit) :: rest => do
    let some ⟨ds,src⟩ := explain c plan pc exit d
      | throw s!"unresolved {repr d.claim} at {d.pc} from {pc} {repr exit}"
    let ⟨ts,tail⟩ ← collect c plan d rest
    return ⟨ds ++ ts,by
      intro p mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact src.weaken (fun _ m => List.mem_append_left _ m)
      · exact (tail _ later).weaken (fun _ m => List.mem_append_right _ m)⟩

structure From (plan : CallFrame.Plan) (path : Paths c) (d : Need) (deps : List Need) : Prop where
  initial : d.pc = 0 → Starts c d
  edge : ∀ pc ∈ path.live, ∀ exit, (d.pc,exit) ∈ arcs c pc → Explains c plan pc exit d deps

private def initial (c : Context) (d : Need) : Except String (PLift (d.pc = 0 → Starts c d)) :=
  if at_ : d.pc = 0 then
    match start c d with
    | some h => .ok ⟨fun _ => h.down⟩
    | none => .error s!"unresolved initial {repr d.claim}"
  else .ok ⟨fun h => (at_ h).elim⟩

private def one (plan : CallFrame.Plan) (path : Paths c) (d : Need) :
    Except String {deps // From plan path d deps} := do
  let root ← initial c d
  let ⟨ts,all⟩ ← collect c plan d (path.index.getD d.pc [])
  return ⟨ts,root.down,fun pc at_ _ arc => all _ (path.parents pc at_ _ arc)⟩

structure Identity (c : Context) (plan : CallFrame.Plan) (extras : Nat → List Need := fun _ => []) where
  path : Paths c
  needs : List Need
  roots : ∀ pc ∈ path.live, ∀ d ∈ requests c.p.graph pc, ¬automatic c d → d ∈ needs
  extra : ∀ pc ∈ path.live, ∀ d ∈ extras pc, d ∈ needs
  from_ : ∀ d ∈ needs, From plan path d needs

/-- The physical frame stores only the identities used by its SSA instructions.
Follow each needed key backward to a constant, an input, or a defining write,
translating it at every join along the way. -/
def inspect (plan : CallFrame.Plan) (c : Context) (extras : Nat → List Need := fun _ => []) : Except String (Identity c plan extras) := do
  let path ← paths c
  let roots := path.live.flatMap fun pc => (requests c.p.graph pc).filter (!automatic c ·) ++ extras pc
  let prior := fun d => (one plan path d).map Subtype.val
  match ran : reachableFromRoots roots prior with
  | .error e => throw e
  | .ok needs =>
    have holds := (reachableFromRoots_exact ran).2
    return {
      path, needs
      roots := fun pc at_ d need keep => (holds.1 d).mpr (.root (List.mem_flatMap.mpr
        ⟨pc,at_,List.mem_append_left _ (List.mem_filter.mpr ⟨need,by simpa using keep⟩)⟩))
      extra := fun pc at_ d need => (holds.1 d).mpr (.root (List.mem_flatMap.mpr ⟨pc,at_,List.mem_append_right _ need⟩))
      from_ := by
        intro d hit
        obtain ⟨ds,get,sub⟩ := holds.2 d hit
        unfold prior at get
        cases e : one plan path d <;> simp [e,Except.map] at get
        rename_i out
        cases get
        exact ⟨out.property.initial,fun pc at_ exit h => (out.property.edge pc at_ exit h).weaken sub⟩ }

end ViveProofs.Optimization.WordFacts.Physical
