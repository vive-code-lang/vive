-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
import ViveProofs.Effects.Package.Claims

/-! Each successful claim consumes one original header. Its implementation
    comes from a parsed row, and later files cannot claim the same header. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Vive.Surface.Frame.Logical (Header)
open Vive.Source (FrameSource)
open Vive.Source.Rows (Row)
open Vive.Core.Result (bind_ok of_mapError)

def Issued (file : String) (rows : List Row) (contracts : SharedHeaders)
    (name : String) (line : Nat) (body : Header) :=
  ∃ row ∈ rows, ∃ claim decl, Claim.read file row = .ok claim ∧ claim.name = name ∧
    contracts[name]? = some decl ∧ row.number = line ∧ claim.bind decl file line = .ok body

structure Installed (file : String) (rows : List Row) (contracts : SharedHeaders)
    (headers : Vive.Source.Bodies.Headers) (t : ClaimState) : Prop where
  unique : t.2.2.Nodup
  pending : ∀ n, t.1[n]? = if n ∈ t.2.2 then none else contracts[n]?
  claims : ∀ n ∈ t.2.2, ∃ line h, Issued file rows contracts n line h
  source : ∀ line h, t.2.1[line]? = some h →
    headers[line]? = some h ∨ ∃ n ∈ t.2.2, Issued file rows contracts n line h

private theorem initial : Installed file rows contracts headers (contracts,headers,[]) :=
  ⟨by simp,by simp,by simp,fun _ _ hit => .inl hit⟩

private theorem advance (ok : Installed file rows contracts headers prior)
    (here : row ∈ rows) (run : install file prior row = .ok next) :
    Installed file rows contracts headers next := by
  obtain ⟨remaining,local_,names⟩ := prior
  unfold install at run
  dsimp only at run
  obtain ⟨claim,read,run⟩ := bind_ok run
  cases found : remaining[claim.name]? with
  | none => simp [found,throw] at run
  | some decl =>
    rw [found] at run
    obtain ⟨body,bound,run⟩ := bind_ok run
    cases run
    have prior := ok.pending claim.name
    dsimp only at prior
    have unused : claim.name ∉ names := by
      intro used
      rw [if_pos used,found] at prior
      cases prior
    have original : contracts[claim.name]? = some decl := by
      simpa [unused,found] using prior.symm
    have issued : Issued file rows contracts claim.name row.number body :=
      ⟨row,here,claim,decl,read,rfl,original,rfl,of_mapError bound⟩
    refine ⟨List.nodup_cons.mpr ⟨unused,ok.unique⟩,?_,?_,?_⟩
    · intro n
      dsimp only
      rw [Std.HashMap.getElem?_erase]
      by_cases same : claim.name = n
      · simp [same]
      · simpa [same,Ne.symm same] using ok.pending n
    · intro n member
      rcases List.mem_cons.mp member with rfl|mem
      · exact ⟨_,body,issued⟩
      · exact ok.claims _ mem
    · intro line h selected
      dsimp only at selected
      rw [Std.HashMap.getElem?_insert] at selected
      by_cases same : row.number = line
      · subst line
        have eq : body = h := by simpa using selected
        exact .inr ⟨claim.name,List.mem_cons_self,eq ▸ issued⟩
      simp [same] at selected
      rcases ok.source _ _ selected with old|⟨n,mem,prev⟩
      · exact .inl old
      · exact .inr ⟨n,List.mem_cons_of_mem _ mem,prev⟩

private theorem consumed (todo : List Row) (seen : ∀ row ∈ todo, row ∈ rows)
    (ok : Installed file rows contracts headers prior)
    (run : todo.foldlM (install file) prior = .ok out) :
    Installed file rows contracts headers out := by
  induction todo generalizing prior with
  | nil => cases run; exact ok
  | cons row rest ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨next,step,run⟩ := bind_ok run
    exact ih (fun _ h => seen _ (List.mem_cons_of_mem _ h))
      (advance ok (seen _ List.mem_cons_self) step) run

theorem implemented (hit : implementations file src prepared contracts = .ok (rest,unit,claims)) :
    Installed file (implementationRows prepared src).toList contracts prepared.headers (rest,unit.headers,claims) := by
  unfold implementations at hit
  obtain ⟨⟨left,headers,names⟩,run,done⟩ := bind_ok hit
  cases done
  rw [← Array.foldlM_toList] at run
  exact consumed _ (fun _ h => h) initial run

theorem disjoint_claims
    (first : implementations path src before pending = .ok (left,a,used))
    (second : implementations path' src' before' left = .ok (rest,b,more))
    (claimed : n ∈ used) : n ∉ more := by
  intro twice
  obtain ⟨_,_,_,_,_,_,_,_,hit,_⟩ := (implemented second).claims n twice
  have absent := (implemented first).pending n
  simp [claimed,hit] at absent

end ViveProofs.Effects.Package
