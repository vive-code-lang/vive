-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Dependencies
import Vive.Core.Typing.Contracts

/-! The scalar forwarding worklist schedules aliases of an ordinary
    generic and the argument positions reached by physical calls. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core
open ScalarInputs (Forwarding Formal)

theorem indexed (g : Checked) : Forwarding.indexed g = Forwarding.direct g := by
  have eq : (fun n : String => g.proceduresByName[n]?) = g.findProc? := funext (Typing.Contracts.indexed g)
  exact congrArg (fun lookup => ({find? := lookup} : Forwarding g)) eq

def enqueue (seen todo : List Formal) (child : Formal) :=
  if seen.contains child || todo.contains child then todo else child :: todo

def children (g : Checked) (k : Formal) :=
  (ScalarInputs.specializations g k.1).map (fun row => (row.2,k.2)) ++
    (g.findProc? k.1).elim [] (fun q => q.code.toList.flatMap (ByteInputs.edges k.2))

private theorem args (f : Formal → α → α) (as : List (Nat × Nat)) (i) (n : String) (init : α) :
    (as.filterMap (fun (a,j) => if a == i then some (n,j) else none)).foldl (fun s x => f x s) init =
      as.foldl (fun s (a,j) => if a == i then f (n,j) s else s) init := by
  induction as generalizing init with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨a,j⟩ := h
    rw [List.foldl_cons,List.filterMap_cons]
    by_cases eq : a == i <;> simp [eq] at * <;> apply ih

private def enqueued (seen : List Formal) (i : Nat) (pending : List Formal) : Instr → List Formal
  | .step (.call name _ args _) _ _ =>
    args.zipIdx.foldl (fun todo (a,j) => if a == i then enqueue seen todo (name,j) else todo) pending
  | _ => pending

private theorem call (ins : Instr) (rs) :
    (ByteInputs.edges i ins).foldl (enqueue seen) rs = enqueued seen i rs ins := by
  unfold ByteInputs.edges
  split
  · exact args (fun x t => enqueue seen t x) _ _ _ _
  · rw [enqueued.eq_2] <;> first | rfl | assumption

private theorem worker (code : List Instr) (rs) :
    (code.flatMap (ByteInputs.edges i)).foldl (enqueue seen) rs = code.foldl (enqueued seen i) rs := by
  induction code generalizing rs with
  | nil => rfl
  | cons ins tail ih => rw [List.flatMap_cons,List.foldl_append,call,ih,List.foldl_cons]

def collect (g : Checked) := ScalarInputs.collect g (.direct g)

theorem step (g : Checked) (n : Nat) (k : Formal) (todo seen : List Formal) :
    collect g (n+1) (k::todo) seen = collect g n ((children g k).foldl (enqueue (k::seen)) todo) (k::seen) := by
  rw [collect,ScalarInputs.collect]
  simp only [children,List.foldl_append,List.foldl_map]
  cases g.findProc? k.1
  · rfl
  · simp only [Option.elim_some,worker,Array.foldl_toList]
    rfl

def Alias (g : Checked) (from_ to_ : Formal) :=
  ∃ ts, (ts,to_.1) ∈ ScalarInputs.specializations g from_.1 ∧ from_.2 = to_.2

private theorem outgoing (q : CheckedProc) : j ∈ q.code.toList.flatMap (ByteInputs.edges i) ↔ Sends q i j := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨op,m,uses⟩
    unfold ByteInputs.edges at uses
    split at uses
    · obtain ⟨⟨a,b⟩,in_,eq⟩ := List.mem_filterMap.mp uses
      dsimp only at eq
      split at eq
      · rename_i actual
        cases eq_of_beq actual
        cases Option.some.inj eq
        exact ⟨_,_,_,_,_,m,List.mk_mem_zipIdx_iff_getElem?.mp in_⟩
      · contradiction
    · cases uses
  · obtain ⟨n,j⟩ := j
    rintro ⟨ts,xs,ws,y,n',site,m⟩
    refine ⟨_,site,?_⟩
    exact List.mem_filterMap.mpr ⟨(i,j),List.mk_mem_zipIdx_iff_getElem?.mpr m,by simp⟩

theorem forwards (g : Checked) :
    j ∈ children g k ↔ Alias g k j ∨ ∃ q, g.findProc? k.1 = some q ∧ Sends q k.2 j := by
  obtain ⟨name,i⟩ := j
  unfold children
  rw [List.mem_append]
  apply or_congr
  · constructor
    · intro m
      obtain ⟨⟨ts,d⟩,hit,eq⟩ := List.mem_map.mp m
      obtain ⟨rfl,h⟩ := Prod.mk.inj eq
      exact ⟨ts,hit,h⟩
    · rintro ⟨ts,m,h⟩
      exact List.mem_map.mpr ⟨(ts,name),m,Prod.ext rfl h⟩
  · cases g.findProc? k.1
    · simp
    · rw [Option.elim_some,outgoing]
      simp

theorem child {g : Checked} (ordinary : g.methods = []) (lookup : g.findProc? k.1 = some q) :
    j ∈ children g k ↔ Sends q k.2 j := by
  rw [forwards,lookup]
  simp [Alias,ScalarInputs.specializations,ordinary,List.lookup,lookup]

end ViveProofs.Inputs.Scalar
