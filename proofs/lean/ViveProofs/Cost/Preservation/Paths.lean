-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Preservation.Trace
import ViveProofs.Cost.Preservation.Operands

/-! Each preservation test traverses a two-state control graph. The membership count includes repeated successors. -/
namespace ViveProofs.Cost.Preservation

open Vive.Core CallFrame

open Vive.Analysis.Reachable
open Worklist (weight degree growth)

private def points (n : Nat) := (List.range n).flatMap fun i => [(i,false),(i,true)]

private theorem point_count (n : Nat) : (points n).length = 2*n := by
  have aux (xs : List Nat) : (xs.flatMap fun i => [(i,false),(i,true)]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons _ _ ih => simp [ih]; omega
  simp only [points,aux,List.length_range]

private theorem arity_max (code : Array Instr) (plan : Plan) (i : Nat) (x : Nat × Bool) :
    degree (edges code plan i) x ≤ 2 := by
  change (advance code plan i x.1 x.2).length ≤ 2
  unfold advance
  repeat' first | split | simp

private theorem support (code : Array Instr) (plan : Plan) (i : Nat) :
    Worklist.Supported (edges code plan i) (points code.size) := by
  rintro ⟨pc,b⟩ nz
  have hi : pc < code.size := by
    by_cases lt : pc < code.size
    · exact lt
    simp [degree,Except.toOption,edges,advance,Array.getElem?_eq_none (by omega : code.size ≤ pc)] at nz
  exact List.mem_flatMap.mpr ⟨pc,List.mem_range.mpr hi,by cases b <;> simp⟩

abbrev inspected (code : Array Instr) (plan : Plan) (i : Nat) := reachableFromRoots [(0,true)] (edges code plan i)

/-- One membership probe at entry, then one for each produced successor. -/
def probes (code : Array Instr) (plan : Plan) (i : Nat) :=
  1 + weight (degree (edges code plan i)) ((inspected code plan i).toOption.getD [])

theorem body_cost (code : Array Instr) (plan : Plan) (i : Nat) :
    ∃ xs, ∃ ok : inspected code plan i = .ok xs, ∃ w, Worklist.Counted (reachableFromRoots_scan ok) w ∧
      w.probes = probes code plan i ∧ w.probes ≤ 1+4*code.size ∧
      w.transfers = xs.length ∧ w.transfers ≤ w.probes ∧ w.peak ≤ 1+2*code.size := by
  let inspect_ := edges code plan i
  let pcs := points code.size
  obtain ⟨xs,read_⟩ := paths_finite code plan i
  have once := (reachableFromRoots_exact read_).1
  have cost (f : Nat × Bool → Nat) (n : Nat) (cap : ∀ x, f x ≤ n) (zero : ∀ x, degree inspect_ x = 0 → f x = 0) :
      weight f xs ≤ pcs.length*n :=
    Nat.le_trans (Worklist.within once (fun x _ h => support code plan i x (fun none_=>h (zero x none_))))
      (Worklist.weight_le f pcs (fun x _=>cap x))
  have probes_ := cost (degree inspect_) 2 (arity_max code plan i) (fun _ h=>h)
  have pending := cost (growth inspect_) 1 (fun x=>by
    have cap := arity_max code plan i x
    change degree (edges code plan i) x - 1 ≤ 1
    omega) (fun x h=>by rw [growth,h])
  rw [show pcs.length = 2*code.size from point_count _] at probes_ pending
  dsimp only [inspect_] at probes_ pending
  obtain ⟨w,m,transfers,counts,small,peak⟩ := Worklist.reader read_
  simp only [List.length_singleton] at counts peak
  refine ⟨xs,read_,w,m,?_,by omega,transfers,small,by omega⟩
  simpa only [probes,inspected,read_,Except.toOption,Option.getD_some] using counts

abbrev Test := Plan × Claim

/-- Allow one predicate invocation per pop, including stale pops. The
    final full scan tests the remaining claims under the final plan. -/
def tests (hs : History) (out : Plan) : List Test :=
  hs.map (fun v=>(v.plan,v.key)) ++ out.toList.map (out,·)

theorem tests_count (hs : History) (out : Plan) : (tests hs out).length = hs.length + out.size := by simp [tests]

def membership (lookup : Bodies) (t : Test) :=
  (lookup t.2.1).elim 0 fun code => probes code t.1 t.2.2.1

def longest (rows : Rows) := rows.foldr (fun (_,code) n=>max code.size n) 0

theorem within {xs : Rows} (h : (n,code) ∈ xs) : code.size ≤ longest xs := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_max_left ..
    obtain ⟨_,_⟩ := a
    exact Nat.le_trans (ih m) (Nat.le_max_right ..)

theorem Input.inspect (s : Input lookup names rows) (t : Test) :
    membership lookup t ≤ 1+4*longest rows := by
  unfold membership
  cases hit : lookup t.2.1 with
  | none => exact Nat.zero_le _
  | some code =>
    change probes code t.1 _ ≤ _
    obtain ⟨_,_,w,_,measure,small,_⟩ := body_cost code t.1 t.2.2.1
    have limit := within (s.inventory _ _ hit)
    omega

theorem Input.overall (s : Input lookup names rows) (hs : History) (out : Plan) :
    weight (membership lookup) (tests hs out) ≤ (hs.length + out.size) * (1+4*longest rows) := by
  rw [←tests_count]
  exact Worklist.weight_le _ _ (fun x _=>s.inspect x)

end ViveProofs.Cost.Preservation
