-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Recovery.Binders
import ViveProofs.Cost.Cache.Inputs
import ViveProofs.Packages.Reselection.Bodies

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (clientSignature InputKey)
open Admission (Bodies Body)
open Diagnostics.Cache (key)
open Cost.Cache (entry)


private def noted (p : Proc × Bool) := procedure (InputKey.withoutLocations (clientSignature p.1))

private theorem label (p : Proc × Bool) : (noted p).name = p.1.name := by
  change (clientSignature _).name = _
  unfold clientSignature
  repeat' first | rfl | split

theorem signature_header (p : Proc) : SSA.signature (Admission.header p) = SSA.signature p := by
  apply Array.toList_inj.mp
  simp only [Admission.header,SSA.signature,Array.toList_map,List.toList_toArray,List.map_map]
  rfl

private theorem header_exits (good : Exits d) : Exits (Admission.header d) := by
  unfold Exits Admission.header
  rw [List.map_map]
  exact good

theorem planned (s : Admission.Inputs) :
    (expected s).project.signatures = SSA.signatures (s.calls.map noted) := by
  unfold expected extract InputKey.normalized Inputs.project Inputs.signatures
  simp only [List.map_map];rfl

def Indexed (c : Bodies) :=
  ∀ (n : String), let d := c.callees[n]!
    Exits d ∧ SSA.signature d = c.signatures.get! d.name ∧ (d.name ≠ n → c.signatures.get! n = #[])

def Agree (a b : SSA.Signatures) (code : Array Instr) :=
  ∀ (pc : Nat) name ts args wins y n, code[pc]? = some (.step (.call name ts args wins) y n) →
    a.get! name = b.get! name

private theorem actual (ready : Indexed c) (n : String) :
    SSA.signature (noted (entry c n)) = c.signatures.get! (entry c n).1.name :=
  (formal (header_exits (ready n).1)).trans ((signature_header _).trans (ready n).2.1)

theorem missing (ds : List Proc) (absent : ¬∃ d∈ds, d.name=n) : (SSA.signatures ds).get! n = #[] := by
  have none_ : (SSA.signatures ds)[n]? = none := by
    induction ds using fromLast with
    | nil => simp [SSA.signatures]
    | append_singleton xs d ih =>
      have not_ : d.name ≠ n := fun h => absent ⟨d,by simp,h⟩
      have prior := ih (fun ⟨q,m,eq⟩ => absent ⟨q,List.mem_append_left _ m,eq⟩)
      have used : SSA.signatures (xs++[d]) = (SSA.signatures xs).insert d.name (SSA.signature d) := by
        simp [SSA.signatures]
      simp [used,Std.HashMap.getElem?_insert,not_,prior]
  change (SSA.signatures ds)[n]! = _
  rw [Std.HashMap.getElem!_eq_get!_getElem?,none_];rfl

/-- The key's restored signature table supplies the original exit
    masks at each physical call, including repeated targets. -/
theorem signatures {b : Body} (ready : Indexed c) :
    Agree (expected (key c b)).project.signatures c.signatures b.code := by
  rw [planned]
  intro i n ts args wins y k step
  let ins : Instr := .step (.call n ts args wins) y k
  have target : Cost.Cache.Reads.target ins = some n := rfl
  have mem : ins ∈ b.code := Array.mem_of_getElem? step
  let ds := (key c b).calls.map noted
  change (SSA.signatures ds).get! n = _
  by_cases present : ∃ d ∈ ds, d.name = n
  · have hit : (SSA.signatures ds)[n]? = some (c.signatures.get! n) := by
      apply Reselection.signature_of_list ds n _ present
      intro d member_ h
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp member_
      rw [label] at h
      obtain ⟨_,_,name,_,rfl⟩ := Cost.Cache.origin_call m
      exact h ▸ actual ready name
    change (SSA.signatures ds)[n]! = _
    rw [Std.HashMap.getElem!_eq_get!_getElem?,hit]
    rfl
  have different : (entry c n).1.name ≠ n := by
    intro eq
    obtain ⟨x,t,m⟩ := Cost.Cache.visited_call mem target eq
    exact present ⟨noted x,List.mem_map.mpr ⟨x,t,rfl⟩,(label x).trans m⟩
  rw [missing ds present,(ready n).2.2 different]

end ViveProofs.Packages.Codec.Recovery
