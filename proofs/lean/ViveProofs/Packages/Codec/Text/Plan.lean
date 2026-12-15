-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Command
import ViveProofs.Packages.Codec.Text.Intern

namespace ViveProofs.Packages.Codec.Text
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package
open Diagnostics.Editor (Returned)
namespace Files
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

private def termNames (state : PlanFile.State) : List Recipe → Array String
  | [] => state.terms.map fun t => t.key.1
  | r :: rs => termNames (PlanFile.encode state r).1 rs

def reported (plan : LinkPlan) : Json :=
  let summary := (toJson {plan with units := []}).setObjVal! "units" (.arr (plan.units.map Recipe.summary).toArray)
  summary.setObjVal! "termNames" (toJson (termNames {} plan.units))

/-- The writes completed in order on the same handle. -/
def Writes (h : IO.FS.Handle) : List String → IO.RealWorld → IO.RealWorld → Prop
  | [],u,v => u=v
  | d::ds,u,v => ∃ t, Returned (h.putStrLn d) u () t ∧ Writes h ds t v

private theorem parts (h : IO.FS.Handle) (xs : Array String) :
    Returned (xs.forM h.putStrLn) u () v ↔ Writes h xs.toList u v := by
  unfold Array.forM
  rw [←Array.foldlM_toList]
  generalize xs.toList = ds
  induction ds generalizing u with
  | nil => simp [Writes]
  | cons d ds ih =>
    rw [List.foldlM_cons,Returned.then_]
    constructor
    · rintro ⟨_,t,w,rest⟩
      exact ⟨t,w,ih.mp rest⟩
    · rintro ⟨t,w,rest⟩
      exact ⟨(),t,w,ih.mpr rest⟩

/-- Each header follows the new parts it refers to. Both files keep
    planner order and use a single index state across all recipes. -/
def Stream (headers pieces : IO.FS.Handle) (state : PlanFile.State) :
    List Recipe → IO.RealWorld → IO.RealWorld → Prop
  | [],u,v => u=v
  | r::rs,u,v =>
    let (next,row) := PlanFile.encode state r
    ∃ a b, Writes pieces row.parts.toList u a ∧ Returned (headers.putStrLn row.line) a () b ∧
      Stream headers pieces next rs b v

private theorem published (hs ps : IO.FS.Handle) (rs : List Recipe) (state : PlanFile.State) (prev : Array Json) :
    Returned (PlanFile.writeRows hs ps rs state prev) u out v ↔
      Stream hs ps state rs u v ∧ out = ((prev.toList ++ rs.map Recipe.summary).toArray,termNames state rs) := by
  induction rs generalizing u state prev with
  | nil => simp [PlanFile.writeRows,Returned.given,Stream,termNames,eq_comm,and_comm]
  | cons r rs ih =>
    simp only [PlanFile.writeRows,Stream]
    constructor
    · intro ran
      obtain ⟨_,a,add,ran⟩ := Returned.then_.mp ran
      obtain ⟨_,b,head,more⟩ := Returned.then_.mp ran
      obtain ⟨sent,eq⟩ := (ih _ _).mp more
      exact ⟨⟨a,b,(parts ..).mp add,head,sent⟩,by simpa [termNames] using eq⟩
    · rintro ⟨⟨a,b,add,head,sent⟩,eq⟩
      exact Returned.then_.mpr ⟨(),a,(parts ..).mpr add,Returned.then_.mpr
        ⟨(),b,head,(ih _ _).mpr ⟨sent,by simpa [termNames] using eq⟩⟩⟩

def Written (output : String) (rs : List Recipe) (u v : IO.RealWorld) :=
  ∃ h a p b, Returned (IO.FS.Handle.mk (output ++ ".recipes") .write) u h a ∧
    Returned (IO.FS.Handle.mk (output ++ ".parts") .write) a p b ∧ Stream h p {} rs b v

theorem publish_plan (output : String) (plan : LinkPlan) :
    Returned (publishPlan output plan) u data v ↔ Written output plan.units u v ∧ data = reported plan := by
  unfold publishPlan IO.FS.withFile
  constructor
  · intro done
    obtain ⟨units,_,writes,tail⟩ := Returned.then_.mp done
    obtain ⟨rfl,rfl⟩ := Returned.given.mp tail
    obtain ⟨h,a,openH,writes⟩ := Returned.then_.mp writes
    obtain ⟨p,b,openP,rows⟩ := Returned.then_.mp writes
    obtain ⟨put,eq⟩ := (published h p plan.units {} #[]).mp rows
    exact ⟨⟨h,a,p,b,openH,openP,put⟩,by rw [eq];rfl⟩
  · rintro ⟨⟨h,a,p,b,openH,openP,put⟩,rfl⟩
    have rows := (published (out := ((plan.units.map Recipe.summary).toArray,termNames {} plan.units)) h p plan.units {} #[]).mpr ⟨put,rfl⟩
    exact Returned.then_.mpr ⟨_,v,Returned.then_.mpr ⟨h,a,openH,Returned.then_.mpr ⟨p,b,openP,rows⟩⟩,rfl⟩

private def plan (input output : String) : IO PUnit := do
  let result ← process LinkRequest.packages LinkRequest.compileSources input
  let data ← publishPlan output result
  IO.FS.writeFile output (Vive.JsonOutput.document data)
  return

private theorem plan_eq (input output : String) : command ["plan",input,output] = attempt (plan input output) := by
  simp only [command,attempt,bind_pure]
  congr 2
  change (((do
      let r : LinkRequest ← fetch input
      let units ← r.packages.mapM readImage
      let result ← IO.ofExcept (r.compileSources units)
      let data ← publishPlan output result
      IO.FS.writeFile output (Vive.JsonOutput.document data)
      return (input, result.units.toArray)) >>= fun _ => pure ()) >>= pure) = _
  unfold plan process
  simp only [bind_assoc, bind_pure, pure_bind]

theorem plan_iff (input output : String) :
    Returned (command ["plan",input,output]) u 0 v ↔
    ∃ req docs result s t, Captured LinkRequest.packages input u req docs s ∧
      applyTo LinkRequest.compileSources req docs = .ok result ∧ Written output result.units s t ∧
      Returned (IO.FS.writeFile output (Vive.JsonOutput.document (reported result))) t () v := by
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
