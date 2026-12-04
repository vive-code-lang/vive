-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Notification
import ViveProofs.Optimization.BitDemand.Calls.Queue

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (Collected Formals)

variable {net : Network g} {fs : Formals}

def arity (net : Network g) (name : String) := (proc net name).decl.args.length
def initialInput (net : Network g) (name : String) : Masks := Array.replicate (arity net name) 0
def initialOutput (net : Network g) (name : String) : Masks :=
  Array.replicate (arity net name) (if external net name then all else 0)

private theorem allocate_map (xs : List String) (field : Round g fs → Std.HashMap String α) (make : String → α)
    (write : ∀ r n, field (allocate net r n) = (field r).insert n (make n)) (r : Round g fs) (key : String) :
    (field (xs.foldl (allocate net) r))[key]? = if key ∈ xs then some (make key) else (field r)[key]? := by
  induction xs generalizing r with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,write,Std.HashMap.getElem?_insert]
    by_cases e : key = x
    · subst key; simp
    · simp [e,Ne.symm e]

private theorem allocate_other (xs : List String) (r : Round g fs) :
    let s := xs.foldl (allocate net) r
    s.queue = r.queue ∧ s.plans = r.plans := by
  induction xs generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => exact ih (allocate net r x)

theorem begin_keys (k : String) :
    let start := begin net fs
    let mask := initialOutput net k
    start.inputs[k]? = (if k ∈ net.active then some (initialInput net k) else none) ∧
      start.outputs[k]? = (if k ∈ net.active then some (Outputs.mk mask mask) else none) := by
  unfold begin
  dsimp only
  rw [allocate_map _ Round.inputs (initialInput net) (by intros; rfl),
      allocate_map _ Round.outputs (fun n => Outputs.mk (initialOutput net n) (initialOutput net n)) (by intros; rfl)]
  simp [Std.HashSet.mem_toList]

theorem begin_queue (net : Network g) (fs : Formals) :
    (begin net fs).queue = ⟨net.active.toList,net.active⟩ ∧ (begin net fs).plans = Collected.empty :=
  allocate_other _ _

/-- All active policies have an entry of the declared arity.
Externally visible results begin with every bit demanded. -/
structure Funded (net : Network g) (r : Round g fs) : Prop where
  input : Allocated net r.inputs
  output : ∀ n ∈ net.active, r.outputs.contains n
  arguments : ∀ n ∈ net.active, Grows (initialInput net n) (r.inputs.get! n)
  returns : ∀ n ∈ net.active, ∀ ok, Grows (initialOutput net n) (returned (r.outputs.get! n) ok)
  plans : ∀ n : String, n ∉ net.wide → r.plans.plans[n]? = none

theorem Funded.initial (net : Network g) (fs : Formals) : Funded net (begin net fs) := by
  have key := begin_keys (net := net) (fs := fs)
  constructor
  · intro n
    rw [Std.HashMap.contains_eq_isSome_getElem?,(key n).1]
    split <;> simp_all
  · intro n has
    rw [Std.HashMap.contains_eq_isSome_getElem?,(key n).2,if_pos has]
    rfl
  · intro n has
    simp [getElem!_def,(key n).1,has,Grows.self]
  · intro n has ok
    simp [getElem!_def,(key n).2,has,returned,Grows.self]
  · intro n _
    simp [(begin_queue net fs).2,Collected.empty]

end ViveProofs.Optimization.BitDemand.Calls
