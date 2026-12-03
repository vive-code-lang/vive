-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Host.Supply
import ViveProofs.HostEntry.Arguments
import ViveProofs.Scheduling.Lexical.Certificate

namespace ViveProofs.Scheduling.Lexical.Host
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical (resultWidth)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actual Actuals Formal Formals aligned)
open ViveProofs.HostEntry (Arguments Initial)

private def cells (args : Actuals) (out : Nat) : List (Option Value) :=
  args.map (some ∘ Actual.encode) ++ List.replicate out none

private theorem empty (ss : List Slot) (h : ss.map Slot.live = List.replicate n false) :
    Arguments rs ss xs k slots bs ↔ xs = [] ∧ slots = List.replicate n none ∧ bs = #[] := by
  induction ss generalizing n slots with
  | nil =>
    cases n <;> cases h
    constructor
    · intro b; cases b; simp
    · rintro ⟨rfl,rfl,rfl⟩; exact .nil
  | cons s ss ih =>
    cases n with
    | zero => cases h
    | succ n =>
      obtain ⟨vacant,tail⟩ := List.cons.inj h
      constructor
      · intro b; cases b with
        | live yes => simp [vacant] at yes
        | vacant _ rest => obtain ⟨rfl,rfl,rfl⟩ := (ih tail).mp rest; simp [List.replicate_succ]
      · rintro ⟨rfl,rfl,rfl⟩
        exact .vacant vacant ((ih tail).mpr ⟨rfl,rfl,rfl⟩)

private theorem bind_iff (fs : Formals) (ss : List Slot)
    (types : fs.map Formal.type = (ss.filter Slot.live).map (·.ty))
    (abi : ss.map Slot.live = List.replicate fs.length true ++ List.replicate n false) :
    Arguments rs ss xs k slots bs ↔ ∃ args, supplyAll k fs xs = some (args,bs) ∧ slots = cells args n := by
  induction fs generalizing ss xs k slots bs with
  | nil =>
    rw [empty ss abi]
    cases xs <;> simp [cells,supplyAll,and_assoc,eq_comm]; exact and_comm
  | cons f fs ih =>
    cases ss with
    | nil => cases types
    | cons s ss =>
      obtain ⟨live,tail⟩ := List.cons.inj abi
      simp only [List.map_cons,List.filter_cons,live,↓reduceIte,List.cons.injEq] at types
      constructor
      · intro b; cases b with
        | vacant no => simp [live] at no
        | live _ x xs =>
          rw [←types.1] at x
          obtain ⟨a,given,rfl⟩ := binding_iff.mp x
          obtain ⟨args,supplied,rfl⟩ := (ih _ types.2 tail).mp xs
          exact ⟨a::args,by simp [supplyAll,given,supplied],rfl⟩
      · rintro ⟨args,ok,rfl⟩
        cases xs with
        | nil => cases ok
        | cons x xs =>
          cases h : supply k f x with
          | none => simp [supplyAll,h] at ok
          | some pair =>
            obtain ⟨a,first⟩ := pair
            cases t : supplyAll (k+first.size) fs xs with
            | none => simp [supplyAll,h,t] at ok
            | some p =>
              obtain ⟨args,more⟩ := p
              simp [supplyAll,h,t] at ok
              rw [←ok.1,←ok.2]
              exact .live live (types.1 ▸ (supply_binding h).1) ((ih _ types.2 tail).mpr ⟨_,t,rfl⟩)

/-- The fresh lexical store contains the shared literal pool and
    the supplied byte buffers in input order. -/
def start (data : Array (Array UInt8)) (params : Formals) (xs : List HostInput) : Option (Actuals × Memory) :=
  (supplyAll data.size params xs).map fun (args,bs) => (args,{regions := data.map ByteArray.mk ++ bs})

variable (v : Vive.Compiler.Correspondence.Lexical.Borrowed.Verified d q imports nominal encoding)

include v in
theorem initial_iff :
    Initial g q.decl xs slots mem ↔ ∃ args, start g.byteData d.params xs = some (args,mem) ∧ slots = arguments q args := by
  have step bs : Arguments g.records q.decl.args xs g.byteData.size slots.toList bs ↔
      ∃ args, supplyAll g.byteData.size d.params xs = some (args,bs) ∧ slots.toList = cells args (resultWidth q) := by
    rw [v.abi.width]
    exact bind_iff _ _ v.carriers.2 v.abi
  constructor
  · rintro ⟨bs,b,rfl⟩
    obtain ⟨args,supplied,e⟩ := (step bs).mp b
    exact ⟨args,by simp [start,supplied],by simpa [arguments,Vive.Compiler.Correspondence.Lexical.Borrowed.callArgs,cells] using congrArg List.toArray e⟩
  · rintro ⟨args,h,same⟩
    obtain ⟨⟨args,bs⟩,given,eq⟩ := Option.map_eq_some.mp h
    cases eq
    exact ⟨bs,(step bs).mpr ⟨args,given,by rw [same];rfl⟩,rfl⟩

include v in
theorem start_aligned (given : start data d.params xs = some (args,mem)) : aligned q args := by
  obtain ⟨⟨args,bs⟩,packed,eq⟩ := Option.map_eq_some.mp given
  cases eq
  rw [aligned,←v.carriers.2,List.map_map]
  exact supplyAll_carriers packed

end ViveProofs.Scheduling.Lexical.Host
