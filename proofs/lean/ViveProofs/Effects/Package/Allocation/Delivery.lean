-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Address

/-! An exit binds each live name at its requested type, retains
    every previous assignment, and lists lanes in live-name order. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Package.Plan (Both ResultSlots Output Lane Home allocate reusable outputLane reserveOutput)
open Vive.Surface.Layout (carrier carrierCount)
open Vive.Source (Formal)

abbrev Table := Std.HashMap String Output

def Keeps (a b : Table) := ∀ (k : String) (o : Output), a[k]? = some o → b[k]? = some o

theorem Keeps.refl (a) : Keeps a a := fun _ _ h => h

theorem Keeps.then_ (p : Keeps a b) (q : Keeps b c) : Keeps a c :=
  fun k o hit => q k o (p k o hit)

structure Delivered (e : TypeEnv) (p q : Both) : Prop where
  stock : Stock e q
  slots : Retained p.result.slots q.result.slots
  pending : wire q.result = wire p.result
  table : Keeps p.assigned q.assigned

theorem Delivered.start (h : Stock e p) : Delivered e p p := ⟨h,Retained.refl _,rfl,Keeps.refl _⟩

theorem Delivered.then_ (r : Delivered e p q) (s : Delivered e q u) : Delivered e p u :=
  ⟨s.stock,r.slots.then_ s.slots,s.pending.trans r.pending,r.table.then_ s.table⟩

def commit (q : Both × Array Lane) (key : String) (t : Ty) : Both × Output :=
  let o := Output.mk t q.2
  ({q.1 with assigned := q.1.assigned.insert key o},o)

theorem Booked.commit (h : Booked e p t (carrierCount e t) q) (free : p.assigned[k]? = none) :
    Delivered e p (commit q k t).1 := by
  refine ⟨⟨h.stock.homes,?_⟩,h.keeps,h.pending,?_⟩
  · intro n o hit
    rw [show (Allocation.commit q k t).1.assigned = q.1.assigned.insert k ⟨t,q.2⟩ from rfl,
      Std.HashMap.getElem?_insert] at hit
    split at hit
    · cases hit; exact ⟨h.width,h.lanes⟩
    · exact h.stock.assigned n o hit
  · intro n o hit
    have diff : ¬ (k == n) := by
      intro eq
      rw [←beq_iff_eq.mp eq,free] at hit
      cases hit
    simp only [Allocation.commit,Std.HashMap.getElem?_insert,if_neg diff]
    rw [h.assigned,hit]

theorem reserve_issued (h : Stock e p) (free : p.assigned[k]? = none) :
    Delivered e p (reserveOutput e fs p k t).1 := by
  let xs := Array.range (carrierCount e t)
  have base : Booked e p t 0 (p,#[]) := ⟨h,Retained.refl _,rfl,rfl,rfl,by simp⟩
  have result := base.run (fields := fs) (name := k) xs.toList
  rw [Array.length_toList,Array.size_range,Nat.zero_add,Array.foldl_toList] at result
  exact result.commit free

theorem reserved_key (e fs p k t) :
    (reserveOutput e fs p k t).1.assigned[k]? = some (reserveOutput e fs p k t).2 :=
  Std.HashMap.getElem?_insert_self

theorem reserved_type (e fs p k t) : (reserveOutput e fs p k t).2.type = t := rfl

theorem slot_issued (h : Stock e p.1) (ok : Package.Plan.slot e site fs p tok = .ok q) :
    Delivered e p.1 q.1 ∧ ∃ o, q.1.assigned[tok.text]? = some o ∧ fs[tok.text]? = some o.type ∧
      q.2 = p.2 ++ o.names := by
  obtain ⟨plan,live⟩ := p
  unfold Package.Plan.slot at ok
  dsimp only at ok
  cases field : fs[tok.text]? <;> rw [field] at ok
  next => cases ok
  next t =>
    dsimp only at ok
    cases assigned : plan.assigned[tok.text]? <;> rw [assigned] at ok
    next =>
      cases ok
      exact ⟨reserve_issued h assigned,_,reserved_key ..,rfl,rfl⟩
    next prev =>
      dsimp only at ok
      split at ok <;> cases ok
      exact ⟨Delivered.start h,prev,assigned,by simp_all,rfl⟩

def groupNames (out : Table) (xs : List Token) : List String :=
  xs.flatMap (fun n => match out[n.text]? with | some o => o.names.toList | none => [])

def Supported (out : Table) (fields : Std.HashMap String Ty) (xs : List Token) :=
  ∀ tok ∈ xs, ∃ o, out[tok.text]? = some o ∧ fields[tok.text]? = some o.type

theorem members_issued (live : List Token) (h : Stock e p.1) (ok : live.foldlM (Package.Plan.slot e site fs) p = .ok q) :
    Delivered e p.1 q.1 ∧ Supported q.1.assigned fs live ∧
      q.2.toList = p.2.toList ++ groupNames q.1.assigned live := by
  induction live generalizing p with
  | nil => cases ok; exact ⟨Delivered.start h, by simp [Supported],by simp [groupNames]⟩
  | cons x xs ih =>
    obtain ⟨b,head,tail⟩ := bind_ok ok
    obtain ⟨one,o,hit,f,n⟩ := slot_issued h head
    obtain ⟨rest,right,n'⟩ := ih one.stock tail
    have kept := rest.table x.text o hit
    refine ⟨one.then_ rest, List.forall_mem_cons.mpr ⟨⟨o,kept,f⟩,right⟩,?_⟩
    simp [n',n,groupNames,kept]

end ViveProofs.Effects.Package.Allocation
