-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Targets

/-!
# Public scheduling scope across preprocessing profiles

The summary records the strongest common scheduling condition of the
per-target evidence. A mixed group of solitary and joining computations
admits recurrent selectors across the entire group. The stock selector
satisfies all of the conditions.
-/
namespace Vive.Compiler.Service.Worker
open C.Service (Profile Report Response)
open C.Service.Body.Scheduling (Granularity Recurrent stock_prompt)
variable {c : Product p trusted opts} {model schedule}

inductive Strength where
  | stock | solo | joined | recurrent
  deriving DecidableEq

def Strength.name : Strength → String
  | .stock => "stock"
  | .solo => "any-selector"
  | .joined => "all-orders"
  | .recurrent => "recurrent"

def Strength.allowed (s : Strength) (ticks : Nat → Nat) : Prop :=
  match s with
  | .stock => ticks = id
  | .solo => True
  | .joined | .recurrent => Recurrent ticks

def Orders.strength : Orders c model schedule → Strength
  | .fixed _ => .stock
  | .solo _ => .solo
  | .joined .. => .joined

def Orders.bound : Orders c model schedule → Nat
  | .joined _ ok => ok.budget
  | _ => fuel

theorem Orders.allowed (ord : Orders c model schedule) : ord.strength.allowed ticks ↔ ord.Offered ticks := by
  cases ord <;> rfl

private def summarize (all : List Strength) :=
  if all.all (· == .solo) then Strength.solo
  else if all.all (· == .joined) then .joined
  else if all.contains .stock then .stock
  else .recurrent

private theorem standard (s : Strength) : s.allowed id := by
  cases s <;> first | rfl | exact True.intro | exact stock_prompt.recurrent

private theorem member (in_ : s ∈ all) (take : (summarize all).allowed ticks) : Strength.allowed s ticks := by
  unfold summarize at take
  split at take
  · rename_i same
    have eq := List.all_eq_true.mp same s in_
    simp only [beq_iff_eq] at eq
    rwa [eq]
  split at take
  · rename_i same
    have eq := List.all_eq_true.mp same s in_
    simp only [beq_iff_eq] at eq
    rwa [eq]
  split at take
  · change ticks = id at take
    subst ticks
    exact standard s
  rename_i misses
  cases s with
  | stock => simp [in_] at misses
  | solo => exact True.intro
  | joined | recurrent => exact take

namespace Targets.Family

def proof (all : Family c) (target : Profile) (kind : Granularity) :=
  (all target).toPair.use kind

def strength (all : Family c) (kind : Granularity) :=
  summarize (Profile.all.map (fun p => (proof all p kind).strength))

private def maximum : List Nat → Nat
  | [] => 0
  | n::ns => max n (maximum ns)

private theorem below (mem : n ∈ boundList) : n ≤ maximum boundList := by
  induction boundList with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

def bound (all : Family c) (kind : Granularity) :=
  maximum (Profile.all.map (fun p => (proof all p kind).bound))

theorem sufficient (all : Family c) (target : Profile) (kind : Granularity) :
    (proof all target kind).bound ≤ bound all kind :=
  below (List.mem_map.mpr ⟨target,target.listed,rfl⟩)

private theorem joinedMember (m : x ∈ kinds) (h : summarize kinds = .joined) : x = Strength.joined := by
  unfold summarize at h
  split at h <;> try contradiction
  split at h
  · rename_i all
    simpa using List.all_eq_true.mp all x m
  split at h <;> contradiction

theorem joined (all : Family c) (target : Profile) (kind : Granularity) (h : strength all kind = .joined) :
    ∃ base cert, proof all target kind = .joined base cert ∧ cert.budget ≤ bound all kind := by
  have eq : (proof all target kind).strength = .joined := joinedMember (List.mem_map.mpr ⟨target,target.listed,rfl⟩) h
  have enough := sufficient all target kind
  cases e : proof all target kind <;> simp only [e,Orders.strength,Orders.bound] at eq enough <;> try contradiction
  exact ⟨_,_,rfl,enough⟩

theorem offers (all : Family c) (target : Profile) (kind : Granularity)
    (chosen : (strength all kind).allowed ticks) : (proof all target kind).Offered ticks := by
  apply (Orders.allowed _).mp
  exact member (List.mem_map.mpr ⟨target,target.listed,rfl⟩) chosen

theorem invocation (all : Family c) (target : Profile) (kind : Granularity)
    (choose : (strength all kind).allowed ticks) (route : flags? p args = some flags)
    (parsed : Runtime.Service.RunOptions.parse {} flags = .ok cfg) (use_ : observe || Vive.Compiler.Service.selected p)
    (ok : (proof all target kind).image.body.environment = false ∨ env = true) (text_ : Vive.Compiler.reference p args = .ok text) :
    let ord := proof all target kind
    Vive.Compiler.executable p observe policy trusted opts = .ok c.unit ∧ ord.image.text ∈ c.unit.definitions ∧
      C.Service.Parser.wrapperAt ord.image.text target = .ok ord.image.body ∧
      ∃ report k, Report.decode text = .ok report ∧
        ∀ n ≥ k, ord.execute ticks env cfg n = .ok (Response.ordinary target.observe report) :=
  (all target).invocation kind (offers all target kind choose) route parsed use_ ok text_

end Targets.Family
end Vive.Compiler.Service.Worker
