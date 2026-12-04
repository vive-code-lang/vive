-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.MapQueries

/-!
# Delegating a typed request from an acyclic wrapper

A guarded provider may forward unchanged actual arguments
to one library operation. Its other calls are normalized
independently. The precondition places each required role
at its actual position in the wrapper, allowing unrelated
arguments and scalar guards to vary.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open Results (Agrees)

namespace Delegation

abbrev RawNames (g : Checked) := Exact.Termination.Names (Quiet g)
def ask (ids : List Nat) (s : Slots) := (ids.map (s[·]!)).toArray

theorem asking (ids : List Nat) (eq : ∀ i ∈ ids, (s : Slots)[i]! = (t : Slots)[i]!) : ask ids s = ask ids t := by
  unfold ask
  rw [List.map_congr_left eq]

def Retained (g : Checked) (who : String) (ids : List Nat) (held : Bool) (s : Slots) :=
  held → QuietAt g who (ask ids s)

def Protected (g : Checked) (q : CheckedProc) (who : String) (ids : List Nat) (pc : Nat) (held : Bool) :=
  ∀ s, Retained g who ids held s → Stops g q pc s

def visits (q : CheckedProc) (i : Nat) : Option (String × List Nat) :=
  match (q.code[i]? : Option Instr) with
  | some (.step (.call n _ ids []) ..) => some (n,ids)
  | _ => none

theorem protectedCall (v : visits q pc = some (key,ids)) (r : QuietAt g key (ask ids s)) : ChildrenAt g q pc s := by
  intro name ts xs ws y n actual parents site prepare
  cases ws <;> simp [visits,site] at v
  obtain ⟨rfl,rfl⟩ := v
  rw [prepare_empty] at prepare
  cases prepare
  exact r

private def children (names : RawNames g) (q : CheckedProc) (who : String) (ids : List Nat) (i : Nat) (b : Bool) :
    Option (PLift (∀ s, Retained g who ids b s → ChildrenAt g q i s)) := do
  if ok : b ∧ visits q i = some (who,ids) then
    return ⟨by intro _ h; exact protectedCall ok.2 (h ok.1)⟩
  let ⟨all⟩ ← (called names q i).toOption
  return ⟨by intro s _; exact all.at_⟩

def trace (names : RawNames g) (q : CheckedProc) (who : String) (ids : List Nat) :
    Nat → (i : Nat) → (held : Bool) → Option (PLift (Protected g q who ids i held))
  | 0,_,_ => none
  | fuel+1,i,b => do
    let kids ← children names q who ids i b
    let kept := b && ids.all (keeps q i)
    let ⟨ok⟩ ← collect (fun j => trace names q who ids fuel j kept) (edges q i)
    return ⟨by
      intro s pre
      apply stopsAt (kids.down s pre)
      intro j t step
      apply ok j step.present
      intro still
      obtain ⟨live,all⟩ := Bool.and_eq_true_iff.mp still
      rw [asking ids (fun a h => step.sameSlot (List.all_eq_true.mp all a h))]
      exact pre live⟩

def input : List Nat → Fields → Shape
  | i::xs,c::fs => [[c.fact (.slot i)]] :: input xs fs
  | _,_ => []

theorem decoded (len : ids.length = fs.length) (typed : Agrees (input ids fs) represented s) :
    ∃ data, ids.map (s[·]!) = emit fs data := by
  induction ids generalizing fs with
  | nil =>
    cases fs <;> try contradiction
    exact ⟨(),rfl⟩
  | cons i ids ih =>
    cases fs <;> try contradiction
    rename_i c fs
    have both : (∃ x, s[i]! = c.make x) ∧ Agrees (input ids fs) represented s := by
      simpa [input,Agrees,Results.Profile.holds,Results.Format.holds,Results.Clause.holds,c.valid,Results.Place.read] using typed
    obtain ⟨x,h⟩ := both.1
    obtain ⟨xs,k⟩ := ih (by simpa using len) both.2
    exact ⟨(x,xs),by simp [emit,k,h]⟩

theorem valid {callee : CheckedProc} (found : Machine.findProc g who = .ok callee) (a : Serves g callee role)
    (len : ids.length = role.args.length) (typed : Agrees (input ids role.args) represented s) : QuietAt g who (ask ids s) := by
  intro σ policy oracle mem host inf
  obtain ⟨_,actual,_,busy⟩ := inf
  cases Except.ok.inj (actual.symm.trans found)
  obtain ⟨data,h⟩ := decoded len typed
  have eq : ask ids s = encoded role.args data := congrArg List.toArray h
  obtain ⟨_,_,_,_,_,run,_⟩ := a data policy mem
  rw [eq] at busy
  exact ordinary run busy

def candidate (entry : Entry) (who : String) (ids : List Nat) : LibraryCheck := fun src name => do
  let g := src.suppliers
  match c : Machine.findProc g who with
  | .error _ => none
  | .ok callee =>
    if ok : ids.length = entry.io.args.length then
      let ⟨serves⟩ ← entry.reader g callee
      match root : Machine.findProc g name with
      | .error _ => none
      | .ok q =>
        if args : sameInput q then
          let ⟨ready⟩ ← trace (checkWorkers g) q who ids (q.code.size+1) 0 true
          return ⟨⟨input ids entry.io.args,fun _ => []⟩,by
            intro s typed _
            refine ⟨?_,fun _ => emptySlots⟩
            intro σ policy oracle mem host inf
            obtain ⟨_,found,_,div⟩ := inf
            cases Except.ok.inj (found.symm.trans root)
            have h : Retained g who ids true (entrySlots q s) := by
              intro _
              rw [asking ids (fun i _ => initialSlot args s i)]
              exact valid c serves ok typed
            exact ready _ h _ _ _ _ div⟩
        none
    none

def read : LibraryCheck := fun src name => do
  let q ← src.suppliers.findProc? name
  for pc in [:q.code.size] do
    if let some (who,ids) := visits q pc then
      if let some ok := candidate Mapping.Lookup.entry who ids src name then return ok
  none

end Delegation

end ViveProofs.Ownership.Termination.Models
