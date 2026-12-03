-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Network

/-! A successful growing-type check assigns each parameter a finite
    rank. Every constraint preserves or increases it. A constructor
    wrapping a parameter requires a strict increase. -/
namespace Vive.Core.TypeGrowth

open Vive.ControlFlow (Components)
open Vive.ControlFlow.Forest (level Ordered)

private theorem cells (xs : List Nat) (arr : Array Nat) (color : Nat) :
    (xs.foldl (fun a i => a.set! i color) arr).size = arr.size := by
  induction xs generalizing arr <;> simp_all [Array.set!]

private theorem set (arr : Array Nat) (hi : v < arr.size) (color pc) :
    (arr.set! pc color)[v]! = if pc = v then color else arr[v]! := by
  have bound : v < (arr.setIfInBounds pc color).size := by simpa using hi
  rw [Array.set!,getElem!_pos (arr.setIfInBounds pc color) v bound,Array.getElem_setIfInBounds hi,getElem!_pos arr v hi]

private theorem layer (xs : List Nat) (arr : Array Nat) (color : Nat) (hi : v < arr.size) :
    (record arr (xs,color))[v]! = if v ∈ xs then color else arr[v]! := by
  unfold record
  induction xs generalizing arr with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (by simpa [Array.set!] using hi),set _ hi]
    by_cases eq : x = v
    · simp [eq]
    · simp [eq,Ne.symm eq]

private theorem number (ord : Ordered g gs) (arr : Array Nat) (start : Nat) (hi : v < arr.size) :
    ((gs.zipIdx start).foldl record arr)[v]! = if v ∈ gs.flatten then start+level gs v else arr[v]! := by
  induction ord generalizing arr start with
  | empty => simp
  | @layer gs xs ord fresh closed ih =>
    rw [List.zipIdx_cons,List.foldl_cons,ih _ _ (by simpa only [record,cells] using hi),layer _ _ _ hi]
    by_cases here : v ∈ xs
    · simp [here,fresh _ here,level]
    · simp [here,level,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem color_eq (v : Nat) (inside : v < (index es).size) : (colors es)[v]! = level (groups es) v := by
  have spec := rows es
  have mem := spec.has.mpr (by simpa using inside)
  unfold colors labels
  rw [number spec.sorted _ _ (by simpa using inside),if_pos mem,Nat.zero_add]

def rank (es : List Edge) (v : Vertex) :=
  ((index es)[v]?).elim 0 (Components.rank (groups es))

private theorem ranked {v : Vertex} (mem : v ∈ index es) :
    rank es v = Components.rank (groups es) (index es)[v]! := by
  rw [rank,Std.HashMap.getElem!_eq_get!_getElem?]
  have present : ((index es)[v]?).isSome := by
    rw [←Std.HashMap.contains_eq_isSome_getElem?]
    exact mem
  cases hit : (index es)[v]? <;> rw [hit] at present <;> first | contradiction | rfl

theorem rank_le (es : List Edge) (v : Vertex) : rank es v ≤ (index es).size := by
  unfold rank
  cases (index es)[v]? with
  | none => exact Nat.zero_le _
  | some i => simpa using (rows es).rank_le i

def Supports (r : Vertex → Nat) (e : Edge) := r e.src + (if e.grows then 1 else 0) ≤ r e.dst

/-- The production SCC check supplies a bounded rank to every
    vertex, including all edges of record and procedure templates. -/
theorem supports (ok : check es = .ok ()) (mem : e ∈ es) : Supports (rank es) e := by
  obtain ⟨src,dst⟩ := present mem
  have src_ := index_bound src
  have dst_ := index_bound dst
  have info := rows es
  have n : (index es)[e.src]! < (graph (index es) es).size := by simpa using src_
  have arc := (arc_iff src_).mpr ⟨e,mem,show Arc (index es) e _ _ from ⟨rfl,rfl⟩⟩
  have diff := (indexed es).mp ok e mem
  unfold Supports
  rw [ranked src,ranked dst]
  cases grow : e.grows
  · exact info.monotone n arc
  have across : level (groups es) (index es)[e.src]! ≠ level (groups es) (index es)[e.dst]! := by
    simpa [bad,grow,color_eq _ src_,color_eq _ dst_] using diff
  exact info.increasing n arc across

inductive Path (es : List Edge) : Vertex → Vertex → Nat → Prop
  | empty : Path es x x 0
  | edge (here : e ∈ es) (next : Path es e.dst y cost) : Path es e.src y (cost + if e.grows then 1 else 0)

theorem charge (ok : check es = .ok ()) (path : Path es x y cost) : rank es x + cost ≤ rank es y := by
  induction path with
  | empty => simp
  | edge mem _ ih =>
    have one := supports ok mem
    unfold Supports at one
    omega

theorem cycle (ok : check es = .ok ()) (path : Path es x x count) : count = 0 := by
  have := charge ok path
  omega

theorem path_bound (ok : check es = .ok ()) (path : Path es x y count) : count ≤ (index es).size := by
  have cost := charge ok path
  have cap := rank_le es y
  omega

/-- A specialization needs a new pool only at a component receiving
    a growing edge. Count such components once, including all tied
    destinations, to omit arbitrarily long chains of bare forwarding. -/
def stages (es : List Edge) :=
  let selected := Std.HashSet.ofList ((es.filter Edge.grows).map (fun e => rank es e.dst))
  ((List.range (index es).size).map Nat.succ).filter selected.contains

def stage (es : List Edge) (v : Vertex) :=
  (stages es).countP (fun i => decide (i ≤ rank es v))

theorem stages_le (es) : (stages es).length ≤ (index es).size := by
  unfold stages
  exact Nat.le_trans (List.length_filter_le ..) (by simp)

theorem stage_le (es) (v) : stage es v ≤ (stages es).length := List.countP_le_length

private theorem points (xs : List Nat) (le : a ≤ b) :
    let at_ := fun k => xs.countP (fun i => decide (i ≤ k))
    at_ a ≤ at_ b ∧ (a < b → b ∈ xs → at_ a < at_ b) := by
  dsimp only
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.countP_cons,List.mem_cons,decide_eq_true_eq]
    obtain ⟨weak,strong⟩ := ih
    constructor
    · split <;> split <;> omega
    rintro lt (eq | later)
    · split <;> split <;> omega
    have more := strong lt later
    split <;> split <;> omega

theorem stage_supports (ok : check es = .ok ()) (mem : e ∈ es) : Supports (stage es) e := by
  have law := supports ok mem
  unfold Supports at *
  have both := points (stages es) (a := rank es e.src) (b := rank es e.dst) (by omega)
  cases h : e.grows
  · exact both.1
  simp only [h,if_true] at law
  apply both.2 law
  have hi := rank_le es e.dst
  apply List.mem_filter.mpr
  constructor
  · exact List.mem_map.mpr ⟨rank es e.dst-1,List.mem_range.mpr (by omega),by omega⟩
  · rw [Std.HashSet.contains_ofList,List.contains_iff_mem]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,h⟩)

end Vive.Core.TypeGrowth
