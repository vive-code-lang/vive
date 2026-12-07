-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Placement
import ViveProofs.Packages.Objects

/-! Saved banks can enter a host worker from a prebuilt object or
    be created by one of its own operations. They pass across calls
    in either direction when the callee can observe a saved bank. -/
namespace ViveProofs.Packages.BankRoots
open Vive.Core Vive.Compiler.Package

abbrev Nodes := List (String × Node)
abbrev Names := Std.HashSet String

def Saves (nodes : Nodes) (n : String) := ∃ node, (n,node) ∈ nodes ∧ node.saves

def Carries (nodes : Nodes) (n : String) := ∃ node, (n,node) ∈ nodes ∧ node.carriesBanks

def Calls (nodes : Nodes) (n k : String) := ∃ node, (n,node) ∈ nodes ∧ k ∈ node.calls

inductive Component (saves carries external : String → Prop) (calls : String → String → Prop) : String → Prop
  | saved : saves n → Component saves carries external calls n
  | imported : carries n → external n → Component saves carries external calls n
  | caller : calls n child → Component saves carries external calls child → Component saves carries external calls n
  | callee : calls parent n → carries n → Component saves carries external calls parent → Component saves carries external calls n

abbrev Observed (nodes : Nodes) (external : Names) :=
  Component (Saves nodes) (Carries nodes) (· ∈ external) (Calls nodes)

theorem Component.congr (a : ∀ n, s n ↔ s' n) (b : ∀ n, c n ↔ c' n)
    (e : ∀ n, i n ↔ i' n) (u : ∀ n k, f n k ↔ f' n k) :
    Component s c i f n ↔ Component s' c' i' f' n := by
  have sa : s = s' := funext fun n => propext (a n)
  have ca : c = c' := funext fun n => propext (b n)
  have ia : i = i' := funext fun n => propext (e n)
  have ua : f = f' := funext fun n => funext fun k => propext (u n k)
  rw [sa,ca,ia,ua]

variable {nodes : Nodes} {external : Names} {n k : String}

private theorem projection (p : String → Node → Bool) :
    n ∈ nodes.filterMap (fun (q,row) => if p q row then some q else none) ↔ ∃ row, (n,row) ∈ nodes ∧ p n row := by
  simp
  constructor
  · rintro ⟨_,row,m,hit,rfl⟩; exact ⟨row,m,hit⟩
  · rintro ⟨row,m,hit⟩; exact ⟨n,row,m,hit,rfl⟩

theorem seeds : n ∈ bankSeeds nodes external ↔ Saves nodes n ∨ (Carries nodes n ∧ n ∈ external) := by
  unfold bankSeeds
  rw [projection (fun n row => row.saves || (row.carriesBanks && external.contains n))]
  simp [Saves,Carries,Std.HashSet.mem_iff_contains,and_or_left,exists_or,←and_assoc,exists_and_right]

private def table (nodes : Nodes) : Names := .ofList (nodes.filterMap fun (n,node) =>
  if node.carriesBanks then some n else none)

private theorem contains : (table nodes).contains n ↔ Carries nodes n := by
  rw [table,Std.HashSet.contains_ofList,List.contains_iff_mem]
  exact projection (fun _ row => row.carriesBanks)

private def pair (nodes : Nodes) (n k : String) :=
  if (table nodes).contains k then [(n,k),(k,n)] else [(n,k)]

private theorem pair_iff : (n,k) ∈ pair nodes a b ↔ (n = a ∧ k = b) ∨ (n = b ∧ k = a ∧ Carries nodes b) := by
  unfold pair
  split <;> simp_all [←contains]

theorem edges : (n,k) ∈ bankEdges nodes ↔ Calls nodes n k ∨ (Calls nodes k n ∧ Carries nodes n) := by
  change (n,k) ∈ nodes.flatMap (fun (a,row) => row.calls.flatMap (pair nodes a)) ↔ _
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨⟨a,row⟩,member,b,site,edge⟩
    rcases pair_iff.mp edge with ⟨rfl,rfl⟩|⟨rfl,rfl,carry⟩
    · exact .inl ⟨row,member,site⟩
    · exact .inr ⟨⟨row,member,site⟩,carry⟩
  · rintro (⟨row,member,site⟩|⟨⟨row,member,site⟩,carry⟩)
    · exact ⟨(n,row),member,k,site,pair_iff.mpr (.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨(k,row),member,n,site,pair_iff.mpr (.inr ⟨rfl,rfl,carry⟩)⟩

private theorem solver : bankComponents nodes external = dependents (bankEdges nodes) (bankSeeds nodes external) := by
  simp only [bankComponents,dependents]
  split <;> rfl

/-- The finite component search includes exactly the observers. -/
theorem components (nodes : Nodes) (external : Names) :
    ∃ found, bankComponents nodes external = .ok found ∧ ∀ n, n ∈ found ↔ Observed nodes external n := by
  classical
  let initial := bankSeeds nodes external
  let links := bankEdges nodes
  let allowed := (initial ++ links.map Prod.fst).filter fun n => decide (Observed nodes external n)
  have allowed_ (n) : n ∈ allowed ↔ (n ∈ initial ∨ n ∈ links.map Prod.fst) ∧ Observed nodes external n := by
    simp only [allowed,List.mem_filter,List.mem_append,decide_eq_true_eq]
  have start : initial ⊆ allowed := by
    intro n hit
    apply (allowed_ _).mpr
    refine ⟨.inl hit,?_⟩
    rcases seeds.mp hit with a|⟨a,b⟩
    · exact .saved a
    · exact .imported a b
  have closed : ∀ a b, (a,b) ∈ links → b ∈ allowed → a ∈ allowed := by
    intro a b edge hit
    refine (allowed_ _).mpr ⟨.inr (List.mem_map.mpr ⟨(a,b),edge,rfl⟩),?_⟩
    have keep := ((allowed_ b).mp hit).2
    rcases edges.mp edge with e|⟨e,c⟩
    · exact .caller e keep
    · exact .callee e c keep
  obtain ⟨found,ok,within⟩ := dependents_least start closed
  refine ⟨found,solver.trans ok,fun n => ⟨fun m => ((allowed_ _).mp (within m)).2,?_⟩⟩
  intro reach
  induction reach with
  | saved h => exact Classical.byContradiction fun no => (unaffected_calls ok no).1 (seeds.mpr (.inl h))
  | imported h k => exact Classical.byContradiction fun no => (unaffected_calls ok no).1 (seeds.mpr (.inr ⟨h,k⟩))
  | caller e _ ih => exact Classical.byContradiction fun no => (unaffected_calls ok no).2 _ (edges.mpr (.inl e)) ih
  | callee e h _ ih => exact Classical.byContradiction fun no => (unaffected_calls ok no).2 _ (edges.mpr (.inr ⟨e,h⟩)) ih

def sources (w : Workers) (objects : Std.HashMap String (List String)) :=
  nativeReferences w.byName (.ofList w.index.definitions) objects

def Required (nodes : Nodes) (external : Names) (hostOnly : Bool) (selection : Option Selection) (n : String) :=
  match selection with
  | some s => n ∈ s.bankRoots
  | none => hostOnly = true ∧ Observed nodes external n

structure Describes (c : Convention) (flags : Std.HashMap String Nat) (hostOnly : Bool)
    (nodes : Nodes) (external : Names) (selection : Option Selection) : Prop where
  flags : c.flags = flags
  host : c.hostOnly = hostOnly
  table : c.observed = .ofList c.bankRoots
  required : ∀ n, n ∈ c.bankRoots ↔ Required nodes external hostOnly selection n

theorem prepare (w : Workers) (flags : Std.HashMap String Nat) (hostOnly : Bool)
    (nodes : Nodes) (objects : Std.HashMap String (List String)) (selection : Option Selection) (headers : HeaderEntries) :
    ∃ c, Convention.prepare w flags hostOnly nodes objects selection headers = .ok c ∧
      Describes c flags hostOnly nodes (sources w objects) selection := by
  cases selection with
  | some s => exact ⟨_,rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
  | none =>
    cases hostOnly with
    | false => exact ⟨_,rfl,rfl,rfl,rfl,by simp [Required]⟩
    | true =>
      obtain ⟨found,ok,picked⟩ := components nodes (sources w objects)
      unfold sources at ok
      refine ⟨⟨flags,true,found,.ofList found,headers⟩,?_,rfl,rfl,rfl,?_⟩
      · simp [Convention.prepare,ok]; rfl
      · simpa [Required] using picked

theorem headers_eq (ran : Convention.prepare w flags only nodes objects selection headers = .ok c) :
    c.headers = headers := by
  unfold Convention.prepare at ran
  split at ran
  · cases ran; rfl
  dsimp only at ran
  split at ran
  · cases ran; rfl
  obtain ⟨_,_,done⟩ := Result.bind_ok ran
  cases done; rfl

theorem prepared {hostOnly : Bool} (ran : Convention.prepare w flags hostOnly nodes objects selection headers = .ok c) :
    Describes c flags hostOnly nodes (sources w objects) selection := by
  obtain ⟨_,ok,h⟩ := prepare w flags hostOnly nodes objects selection headers
  exact Except.ok.inj (ok.symm.trans ran) ▸ h

namespace Describes
variable {flags : Std.HashMap String Nat} (h : Describes c flags only nodes external selection)
include h

theorem fresh : c.fresh n ↔ only = true ∧ ¬Required nodes external only selection n := by
  simp [Convention.fresh,h.host,h.table,Std.HashSet.contains_ofList,←h.required]

theorem banked : c.banked n ↔ (only = false ∨ Required nodes external only selection n) ∧ (flags.getD n 0).testBit 0 := by
  simp [Convention.banked,Convention.fresh,h.flags,h.host,h.table,Std.HashSet.contains_ofList,←h.required]

theorem runtime : c.runtime n ↔
    ((only = false ∨ Required nodes external only selection n) ∧ (flags.getD n 0).testBit 0) ∨
      (flags.getD n 0).testBit 3 := by
  simp [Convention.runtime,h.banked,h.flags]

end Describes
end ViveProofs.Packages.BankRoots
