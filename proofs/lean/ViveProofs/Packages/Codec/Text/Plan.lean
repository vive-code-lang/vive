-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Command

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (command publishPlan LinkPlan Recipe LinkRequest)
open Diagnostics.Editor (Returned)
namespace Files
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

def lines (rs : List Recipe) := rs.map (fun r => (toJson r).compress)

def reported (plan : LinkPlan) : Json :=
  (toJson {plan with units := []}).setObjVal! "units" (.arr (plan.units.map Recipe.summary).toArray)

/-- The writes completed in order on the same handle. -/
def Writes (h : IO.FS.Handle) : List String → IO.RealWorld → IO.RealWorld → Prop
  | [],u,v => u=v
  | d::ds,u,v => ∃ t, Returned (h.putStrLn d) u () t ∧ Writes h ds t v

private def append (h : IO.FS.Handle) (r : Recipe) (acc : Array Json) : IO (ForInStep (Array Json)) := do
  h.putStrLn (toJson r).compress
  return .yield (acc.push r.summary)

private theorem appended (h : IO.FS.Handle) (rs : List Recipe) (prev : Array Json) :
    Returned (forIn rs prev (append h)) u out v ↔
      Writes h (lines rs) u v ∧ out.toList = prev.toList ++ rs.map Recipe.summary := by
  induction rs generalizing u prev with
  | nil =>
    simp only [List.forIn_nil,Returned.given,lines,List.map_nil,Writes,List.append_nil]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,eq⟩; exact ⟨Array.toList_inj.mp eq.symm,rfl⟩
  | cons a rs ih =>
    rw [List.forIn_cons,Returned.then_]
    constructor
    · rintro ⟨next,s,first,rest⟩
      obtain ⟨_,_,put,done⟩ := Returned.then_.mp first
      obtain ⟨rfl,rfl⟩ := Returned.given.mp done
      obtain ⟨tail,eq⟩ := (ih _).mp rest
      exact ⟨⟨_,put,tail⟩,by simpa using eq⟩
    · rintro ⟨⟨t,put,ds⟩,eq⟩
      exact ⟨.yield _,t,Returned.then_.mpr ⟨_,t,put,rfl⟩,(ih _).mpr ⟨ds,by simpa using eq⟩⟩

def Written (output : String) (rs : List Recipe) (u v : IO.RealWorld) :=
  ∃ h t, Returned (IO.FS.Handle.mk (output ++ ".recipes") .write) u h t ∧ Writes h (lines rs) t v

theorem publish_plan (output : String) (plan : LinkPlan) :
    Returned (publishPlan output plan) u data v ↔ Written output plan.units u v ∧ data = reported plan := by
  unfold publishPlan IO.FS.withFile
  simp only [bind_pure]
  constructor
  · intro done
    obtain ⟨units,_,writes,tail⟩ := Returned.then_.mp done
    obtain ⟨rfl,rfl⟩ := Returned.given.mp tail
    obtain ⟨h,t,get,rows⟩ := Returned.then_.mp writes
    obtain ⟨put,eq⟩ := (appended h plan.units #[]).mp rows
    have out : units = (plan.units.map Recipe.summary).toArray := Array.toList_inj.mp eq
    exact ⟨⟨h,t,get,put⟩,by rw [out];rfl⟩
  · rintro ⟨⟨h,t,get,put⟩,rfl⟩
    have rows := (appended (out := (plan.units.map Recipe.summary).toArray) h plan.units #[]).mpr ⟨put,rfl⟩
    exact Returned.then_.mpr ⟨_,v,Returned.then_.mpr ⟨h,t,get,rows⟩,rfl⟩

private def plan (input output : String) : IO PUnit := do
  let result ← process LinkRequest.packages LinkRequest.compile input
  let data ← publishPlan output result
  IO.FS.writeFile output data.compress
  return

private theorem plan_eq (input output : String) : command ["plan",input,output] = attempt (plan input output) := by
  simp only [command,attempt,bind_pure]
  congr 2
  unfold plan process
  simp only [bind_assoc]
  rfl

theorem plan_iff (input output : String) :
    Returned (command ["plan",input,output]) u 0 v ↔
    ∃ req docs result s t, Captured LinkRequest.packages input u req docs s ∧
      applyTo LinkRequest.compile req docs = .ok result ∧ Written output result.units s t ∧
      Returned (IO.FS.writeFile output (reported result).compress) t () v := by
  rw [plan_eq,attempted]
  unfold plan
  constructor
  · intro done
    obtain ⟨result,s,built,more⟩ := Returned.then_.mp done
    obtain ⟨req,docs,reads,compiled⟩ := (processing ..).mp built
    obtain ⟨_,t,published,send⟩ := Returned.then_.mp more
    obtain ⟨_,_,wrote,done⟩ := Returned.then_.mp send
    obtain ⟨_,rfl⟩ := Returned.given.mp done
    obtain ⟨out,rfl⟩ := (publish_plan ..).mp published
    exact ⟨req,docs,result,s,t,reads,compiled,out,wrote⟩
  · rintro ⟨req,docs,r,s,t,reads,compiled,out,wrote⟩
    have actual := (processing ..).mpr ⟨req,docs,reads,compiled⟩
    have put := (publish_plan output r).mpr ⟨out,rfl⟩
    exact Returned.then_.mpr ⟨r,s,actual,Returned.then_.mpr ⟨_,t,put,Returned.then_.mpr ⟨_,v,wrote,rfl⟩⟩⟩

end Files

end ViveProofs.Packages.Codec.Text
