-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Delivery
import ViveProofs.Parser.Declarations.Coverage

/-! The field table maps each name to the declared type of every
    payload position bearing that name. Live coverage gives a
    matching group for each such position. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Layout (Field)
open Vive.Surface.Package.Plan (Output Both)
open ViveProofs.Parser.Declarations (Covers spellings)
open Vive.Surface.Package (ranges)
open Vive.Compiler.Package (WordContract)
abbrev Payload := Token × Field
abbrev Fields := Std.HashMap String Ty

private def put (site : String) (arg : Payload) (fields : Fields) : Package.Result (ForInStep Fields) := do
  let (n,f) := arg
  if let some old := fields[n.text]? then
    unless old == f.type do throw s!"{site}: exit output {n.text} has conflicting payload types"
  return .yield (fields.insert n.text f.type)

private theorem inserting (ok : put site a s = .ok q) :
    q = .yield (s.insert a.1.text a.2.type) ∧ ∀ t, s[a.1.text]? = some t → t = a.2.type := by
  obtain ⟨n,f⟩ := a
  unfold put at ok
  dsimp only at ok
  cases hit : s[n.text]? <;> simp [hit] at ok
  · exact ⟨(Except.ok.inj ok).symm,by simp [hit]⟩
  · split at ok <;>cases ok
    exact ⟨rfl,by simp_all⟩

def Declares (xs : List Payload) (k : String) (ty : Ty) := ∃ a ∈ xs, a.1.text = k ∧ a.2.type = ty

theorem declares_cons : Declares (a::xs) k t ↔ (a.1.text = k ∧ a.2.type = t) ∨ Declares xs k t := by
  simp [Declares]

private theorem field_loop (args : List Payload) (ok : forIn args s (put site) = .ok result_) (k : String) (t : Ty) :
    result_[k]? = some t ↔ s[k]? = some t ∨ Declares args k t := by
  induction args generalizing s with
  | nil => cases ok; simp [Declares]
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨_,one,tail⟩ := bind_ok ok
    obtain ⟨rfl,prev⟩ := inserting one
    rw [ih tail,Std.HashMap.getElem?_insert]
    by_cases eq : x.1.text = k
    · subst k
      simp only [beq_self_eq_true,↓reduceIte,Option.some.injEq,declares_cons,true_and]
      exact ⟨Or.inr,fun h => h.elim (fun hit => .inl (prev _ hit).symm) id⟩
    · simp [eq,Declares]

theorem field_table (ok : Package.Plan.types site args = .ok fields) (k : String) (t : Ty) :
    fields[k]? = some t ↔ Declares args.toList k t := by
  change (forIn args ({} : Fields) (put site) >>= pure) = .ok fields at ok
  rw [bind_pure,←Array.forIn_toList] at ok
  simpa using field_loop args.toList ok k t

def Fits (out : Table) (args : List Payload) := ∀ a ∈ args, ∃ g, out[a.1.text]? = some g ∧ g.type = a.2.type

theorem fitted {e : ExitDecl} {fs : Array Field} (cover : Covers e.live e.payload) (same : e.payload.size = fs.size)
    (ok : Package.Plan.types site (e.payload.zip fs) = .ok fields)
    (live : Supported table fields e.live.toList) : Fits table (e.payload.zip fs).toList := by
  intro a hit
  have eq : (e.payload.zip fs).toList.map Prod.fst = e.payload.toList := by
    rw [Array.toList_zip,List.map_fst_zip (by simp [same])]
  have mem : a.1 ∈ e.payload.toList := by rw [←eq];exact List.mem_map.mpr ⟨a,hit,rfl⟩
  obtain ⟨n,there,key⟩ := List.mem_map.mp ((cover.2 _).mpr (List.mem_map.mpr ⟨a.1,mem,rfl⟩))
  obtain ⟨o,entry,ty⟩ := live n there
  rw [key] at entry ty
  exact ⟨o,entry,Option.some.inj (ty.symm.trans ((field_table ok _ _).mpr ⟨a,hit,rfl,rfl⟩))⟩

end ViveProofs.Effects.Package.Allocation
