-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Liveness
import ViveProofs.ControlFlow.Lifetime

/-! The compiler obtains its tracked mask by following child links
    from local loans and uses the mask to narrow every parent link and
    read set. Derive the backward solver's width from the source frame. -/
namespace ViveProofs.Cost.Liveness

open Vive.Core Check.LoanLiveness
open Vive.Analysis (Links)
open Vive.Analysis.Links (transpose)
open Vive.Analysis.BitClosure (close)
open Bits (Inside Subset)
open Worklist (total weight)

private theorem encoded (indices : List Nat) (bits i : Nat) :
    (indices.foldl (fun m j => m ||| (1 <<< j)) bits).testBit i ↔ bits.testBit i ∨ i ∈ indices := by
  induction indices generalizing bits with
  | nil => simp
  | cons j xs ih => simp only [List.foldl_cons,ih,Bits.addBit,List.mem_cons,or_assoc]

theorem mask_iff : (maskOf xs).testBit i ↔ i ∈ xs := by
  change (List.foldl (fun m j => m ||| (1 <<< j)) 0 xs).testBit i ↔ _
  rw [encoded]; simp

theorem local_index (e : i ∈ localLoans d slots) : i < slots.size := by
  obtain ⟨⟨s,j⟩,at_,eq⟩ := List.mem_filterMap.mp e
  have bound := (List.mem_zipIdx at_).2.1
  dsimp only at eq
  split at eq
  · cases Option.some.inj eq
    simpa using bound
  · contradiction

/-- Initial adjacency storage counts one occurrence per explicitly
    named root and each parent event supplied by an instruction. -/
def occurrences (slots : Array Slot) (info : Array Uses) :=
  weight (fun s => s.1.roots.length) slots.toList.zipIdx + weight (fun u => u.parents.length) info.toList

private structure Adds (a b : Links) (k : Nat) : Prop where
  size : b.size = a.size
  cost : Links.edges b ≤ Links.edges a + k

private theorem Adds.stay (a : Links) (k) : Adds a a k := ⟨rfl,by omega⟩

private theorem Adds.put (a : Links) (i j : Nat) : Adds a (a.modify i (j :: ·)) 1 :=
  ⟨by simp,Links.price _ _ _⟩

private theorem Adds.append (first : Adds a b k) (next : Adds b c m) : Adds a c (k+m) :=
  ⟨next.size.trans first.size,by have := first.cost; have := next.cost; omega⟩

private theorem adding {step : Links → α → Links} {price : α → Nat} {xs : List α} {a : Links}
    (h : ∀ a x, Adds a (step a x) (price x)) : Adds a (xs.foldl step a) (weight price xs) := by
  induction xs generalizing a with
  | nil => exact Adds.stay a 0
  | cons x xs ih => exact (h a x).append ih

private theorem adding_one {α : Type} {step : Links → α → Links} {xs : List α} {a : Links}
    (h : ∀ a x, Adds a (step a x) 1) : Adds a (xs.foldl step a) xs.length := by
  simpa using adding (step := step) (xs := xs) (a := a) (price := fun _ => 1) h

private def addName (lookup : String → Option Nat) (i : Nat) (name : String) (a : Links) : Id (ForInStep Links) :=
  match lookup name with
  | some j => .yield (a.modify i (j :: ·))
  | _ => .yield a

private theorem names (lookup : String → Option Nat) (i : Nat) (xs : List String) (a : Links) :
    Adds a (forIn (m := Id) xs a (addName lookup i)) xs.length := by
  induction xs generalizing a with
  | nil => exact Adds.stay a 0
  | cons x xs ih =>
    rw [List.forIn_cons,List.length_cons,Nat.add_comm xs.length]
    cases h : lookup x <;> simp only [addName,h,pure_bind]
    · exact (Adds.stay a 1).append (ih a)
    · exact (Adds.put a _ _).append (ih _)

private theorem added (slots : Array Slot) (raw : Array Uses) :
    Adds (Array.replicate slots.size []) (parentsOf slots raw) (occurrences slots raw) := by
  simp [parentsOf,Id.run,occurrences,←Array.foldl_toList]
  apply Adds.append
  rotate_left
  · apply adding
    intro a u
    apply adding_one
    rintro ps ⟨i,j⟩
    exact Adds.put _ _ _
  · apply adding
    rintro a ⟨s,i⟩
    exact names _ i _ _


theorem inputs (slots : Array Slot) (raw : Array Uses) :
    (parentsOf slots raw).size = slots.size ∧ Links.edges (parentsOf slots raw) ≤ occurrences slots raw := by
  obtain ⟨size,cost⟩ := added slots raw
  have zero : Links.edges (Array.replicate slots.size []) = 0 := by
    simp only [Links.edges,Array.size_replicate]
    rw [Worklist.total_congr (g := fun _ => 0) (by intro i hi; simp [hi])]
    simp
  exact ⟨by simpa using size,by simpa [zero] using cost⟩

theorem children_spec (ps : Links) :
    let kids := transpose ps.size ps.neighbors
    BitClosure.Targets ps.size kids ∧ Links.edges kids ≤ Links.edges ps := by
  obtain ⟨_,cost,mem⟩ := Links.transpose_spec ps.size ps.neighbors
  exact ⟨fun i j e => ((mem i j).mp e).2.1,cost⟩

private theorem restrict_at (ps : Links) (mask i) (hi : i < ps.size) :
    (restrictParents mask ps).neighbors i = if mask.testBit i then (ps.neighbors i).filter mask.testBit else [] := by
  simp [restrictParents,hi]

theorem restricted (ps : Links) (mask : Nat) :
    (∀ i j, j ∈ (restrictParents mask ps).neighbors i → mask.testBit j) ∧
      Links.edges (restrictParents mask ps) ≤ Links.edges ps := by
  have size : (restrictParents mask ps).size = ps.size := Array.size_mapIdx
  constructor
  · intro i j e
    by_cases hi : i < ps.size
    · rw [restrict_at ps mask i hi] at e
      split at e
      · exact (List.mem_filter.mp e).2
      · contradiction
    rw [Links.neighbors_invalid _ i (by omega)] at e
    contradiction
  · unfold Links.edges
    rw [size]
    apply Worklist.total_le
    intro i hi
    rw [restrict_at ps mask i hi]
    split
    · exact List.length_filter_le _ _
    · simp

theorem positions_size (can d slots tracked code raw) :
    (retainPositions can d slots tracked code raw).size = raw.size := by
  simp [retainPositions,Id.run]
  split <;> simp

structure Input where
  can : Op → Bool
  decl : Proc
  slots : Array Slot
  code : Array Instr
  raw : Array Uses

def input (callees : Std.HashMap String Proc) (quiet : Std.HashSet String) (d : Proc) (code : Array Instr) : Input :=
  let body := ValueInputs.bodyScope d
  let slots := body.slots.toArray
  ⟨canRefuse quiet,d,slots,code,code.map (uses callees body slots)⟩

namespace Input

variable (a : Input)

def width := a.slots.size
def seed := maskOf (localLoans a.decl a.slots)
def initial : Links := parentsOf a.slots a.raw
def children := transpose a.initial.size a.initial.neighbors
def tracked := close a.children a.seed
def population := Bits.count a.width a.tracked
def links := occurrences a.slots a.raw
def positioned := retainPositions a.can a.decl a.slots a.tracked a.code a.raw

private theorem roots : Inside a.width a.seed := fun _ e => local_index (mask_iff.mp e)

private theorem small : a.initial.size = a.width := (inputs a.slots a.raw).1

private theorem child : BitClosure.Targets a.width a.children ∧ Links.edges a.children ≤ a.links := by
  obtain ⟨target,limit⟩ := children_spec a.initial
  exact ⟨a.small ▸ target,Nat.le_trans limit (inputs a.slots a.raw).2⟩

theorem tracked_inside : Inside a.width a.tracked := BitClosure.inside a.roots a.child.1

theorem child_iff : j ∈ a.children.neighbors i ↔ i < a.width ∧ j < a.width ∧ i ∈ a.initial.neighbors j := by
  rw [children,←a.small]
  exact (Links.transpose_spec a.initial.size a.initial.neighbors).2.2 i j

theorem tracked_iff : a.tracked.testBit i ↔ BitClosure.Reaches a.children a.seed i := BitClosure.close_iff

private theorem reverse (i j) (edge : j ∈ (restrictParents a.tracked a.initial).neighbors i) :
    i ∈ a.children.neighbors j := by
  by_cases hi : i < a.initial.size
  · rw [restrict_at _ _ _ hi] at edge
    split at edge <;> try contradiction
    obtain ⟨parent,tracked⟩ := List.mem_filter.mp edge
    exact a.child_iff.mpr ⟨a.tracked_inside j tracked,a.small ▸ hi,parent⟩
  rw [Links.neighbors_invalid _ i (by simpa [restrictParents] using hi)] at edge
  contradiction

def problem : Problem :=
  let rows := dependencies a.can a.decl a.slots a.seed a.code a.raw
  ⟨a.can,a.code,rows.1,rows.2.1,rows.2.2,a.reverse⟩

def transfers := a.problem.limit a.population

theorem parent_bound : BitClosure.links a.problem.parents ≤ a.links :=
  Nat.le_trans (restricted a.initial a.tracked).2 (inputs a.slots a.raw).2

theorem narrowed : a.problem.info = a.positioned.map (Uses.narrow a.tracked) := rfl

theorem info_size : a.problem.info.size = a.raw.size := by
  rw [narrowed,Array.size_map,positioned,positions_size]

theorem read_subset (hi : pc < a.raw.size) : Subset a.problem.info[pc]!.read a.tracked := by
  have valid : pc < a.problem.info.size := a.info_size.symm ▸ hi
  rw [getElem!_pos a.problem.info pc valid]
  simp only [a.narrowed,Array.getElem_map,Uses.narrow]
  intro i hit
  exact (Bool.and_eq_true_iff.mp (Nat.testBit_and .. ▸ hit)).2

theorem target_subset (hit : j ∈ a.problem.parents.neighbors i) : a.tracked.testBit j :=
  (restricted a.initial a.tracked).1 i j hit

theorem ready (can : Feasible a.can) (graph : Targets a.code) (size : a.raw.size = a.code.size) :
    Ready a.problem a.width :=
  ⟨graph,a.info_size.trans size,fun _ hi => a.tracked_inside.subset (a.read_subset (size.symm ▸ hi)),
    fun _ _ e => a.tracked_inside _ (a.target_subset e),can⟩

theorem needed (h : Needed a.problem pc i) (size : a.raw.size = a.code.size) : a.tracked.testBit i := by
  induction h with
  | read hi hit => exact a.read_subset (size.symm ▸ hi) _ hit
  | edge _ _ _ ih => exact ih
  | parent _ link _ => exact a.target_subset link

theorem solution (r : Ready a.problem a.width) (pc_ : pc < a.code.size) :
    Subset a.problem.live[pc]! a.tracked := by
  intro i hit
  exact a.needed ((live_iff r pc_).mp hit) (a.info_size.symm.trans r.widths)

end Input

theorem initial_width : (input callees quiet d code).width = d.slots.length := by
  simp [input,Input.width,ControlFlow.Lifetime.scope_width]

theorem valid (graph : Targets code) :
    let a := input callees quiet d code
    Ready a.problem a.width :=
  Input.ready _ (feasible quiet) graph (by simp [input])

/-- The release planner extends the accelerated solution across paired workers. -/
theorem planned (callees quiet d code) :
    let a := input callees quiet d code
    let g := a.problem
    let p := plan callees quiet d code
    p.mask = a.seed ∧ p.info = g.info ∧ (p.live,p.first) = holdUntilJoin code g.info g.live :=
  ⟨rfl,rfl,rfl⟩

/-- The supply of read bits is the population of the tracked mask,
    even when those bits occupy distant slots in a large frame. -/
structure Budget (a : Input) (first : List Nat) (xs : List Backward.Visit) : Prop where
  ready : Ready a.problem a.width
  children : BitClosure.Run a.children ⟨a.seed,a.seed⟩ first a.tracked
  tracked : BitClosure.Census a.children a.seed first a.tracked
  firstPops : first.length = a.population
  firstTests : BitClosure.tests a.children first ≤ a.links
  backward : Work a.problem a.width xs
  transfers : xs.length ≤ a.transfers
  expansions : Worklist.weight (pops a.problem a.width) xs ≤ a.transfers * a.population
  tests : Worklist.weight (tests a.problem a.width) xs ≤ a.transfers * a.links

private theorem below (a : Input) (ok : Ready a.problem a.width)
    (work : Work a.problem a.width xs) (v : Backward.Visit) (mem : v ∈ xs) :
    Subset (a.problem.step v.input v.state) a.tracked := by
  let g := a.problem
  have front := work.traversal.fronts v mem
  have here := front.ready _ List.mem_cons_self
  have last := least ok
  have closed : Backward.Closed g.code.size g.step g.live :=
    ⟨last.valid.1,fun j hj => by rw [←last.fixed j hj]; exact Subset.refl _⟩
  have prev := front.least _ closed
  have moved := ok.rules.mono v.input here v.state g.live (fun j h => prev j (ok.edges v.input here j h))
  rw [←last.fixed v.input here] at moved
  exact moved.trans (a.solution ok here)

def Accounted (a : Input) := ∃ first xs, Budget a first xs

theorem accounted (a : Input) (ok : Ready a.problem a.width) : Accounted a := by
  obtain ⟨first,trace,found,pop,_,link⟩ := BitClosure.measured a.roots a.child.1
  obtain ⟨xs,run⟩ := measured ok
  have time : xs.length ≤ a.transfers := by
    apply run.traversal.transfers_le
    rw [← live_eq ok]
    exact fun _ hi => Bits.count_mono (a.solution ok hi) _
  refine ⟨first,xs,ok,trace,found,pop,Nat.le_trans link a.child.2,run,time,?_,?_⟩
  · refine Nat.le_trans (Worklist.weight_le _ xs ?_) (Nat.mul_le_mul_right _ time)
    intro v mem
    simpa [pops,expanded,Input.population,Bits.count,List.countP_eq_length_filter] using
      Bits.count_mono (below a ok run v mem) a.width
  · refine Nat.le_trans (Worklist.weight_le _ xs ?_) (Nat.mul_le_mul_right _ time)
    exact fun _ hv => Nat.le_trans (run.closure _ hv).choose_spec.links a.parent_bound

theorem from_code (graph : Targets code) : Accounted (input callees quiet d code) := accounted _ (valid graph)

theorem from_body (ok : ControlFlow.Graph code) : Accounted (input callees quiet d code) :=
  from_code (fun pc hi => (ok.get pc hi).successors)

end ViveProofs.Cost.Liveness
