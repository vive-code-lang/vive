-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.Origins
import Vive.Core.Check.Nominals

/-! The declaration passes establish the typing signature before resolving
    any instructions. A slot with a physical projection refers to an earlier
    home; original source slots have no such annotation. -/
namespace Vive.Core
open Typing Result

namespace Typing.Signature

structure Header (d : Proc) : Prop where
  params : d.params.Nodup
  keys : (d.keyParams ++ d.orderParams).Nodup
  bound : ∀ n ∈ d.keyParams ++ d.orderParams, n ∈ d.params
  yes : d.yes.Nodup
  no : d.no.Nodup
  exits : ∀ n ∈ d.yes ++ d.no, n ∈ d.args.map (·.name)

def Homes (g : Env) : Prop :=
  ∀ a ∈ g.slots.toList.zipIdx, ∀ parent ∈ a.1.placeHome.toList, parent.1 < a.2 ∧
    g.project parent.1 ⟨false,[parent.2]⟩ == some a.1.ty

theorem Homes.empty (plain : ∀ s ∈ d.slots, s.placeHome = none) : Homes (env p d plan) := by
  rintro ⟨s,i⟩ mem n inside
  have slot : s ∈ d.slots := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
  simp [plain s slot] at inside

end Typing.Signature
namespace Check

private theorem params {xs : List String} (done : checkParams xs = .ok ()) : xs.Nodup := by
  obtain ⟨_,ok,_⟩ := bind_ok done
  exact (unique_iff _).mp ok

private theorem allowable {xs : List String} {allows : String → Bool} {reason : String → String}
    (done : forIn xs () (fun name _ => do
      unless allows name do throw (reason name)
      pure (.yield ())) = (Except.ok () : Result Unit)) : ∀ n ∈ xs, allows n = true := by
  refine each done ?_
  intro n _ _ step
  split at step <;> try contradiction
  exact ⟨⟨_,(Except.ok.inj step).symm⟩,by assumption⟩

theorem decl_header (hit : checkDecl p d concrete = .ok ()) : Signature.Header d := by
  unfold checkDecl at hit
  obtain ⟨_,form,hit⟩ := bind_ok hit
  obtain ⟨_,keys,hit⟩ := bind_ok hit
  obtain ⟨_,bound,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨_,exits,_⟩ := bind_ok hit
  have all : ∀ names ∈ [d.yes,d.no], names.Nodup ∧ ∀ n ∈ names, n ∈ d.args.map (·.name) := by
    refine each exits ?_
    intro names _ _ step
    obtain ⟨_,unique,step⟩ := bind_ok step
    obtain ⟨_,tested,step⟩ := bind_ok step
    refine ⟨⟨_,(Except.ok.inj step).symm⟩,(unique_iff _).mp unique,?_⟩
    intro name mem
    have ok := allowable tested name mem
    obtain ⟨arg,match_,eq⟩ := List.any_eq_true.mp ok
    exact List.mem_map.mpr ⟨arg,match_,eq_of_beq eq⟩
  obtain ⟨yes,left⟩ := all d.yes (by simp)
  obtain ⟨no,right⟩ := all d.no (by simp)
  exact ⟨params form,(unique_iff _).mp keys,by simpa using allowable bound,yes,no,List.forall_mem_append.mpr ⟨left,right⟩⟩

theorem decl_slots (checked : checkDecl p d concrete = .ok ()) : checkSlotDeclarations p d = .ok () := by
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,slot,_⟩ := bind_ok checked
  exact slot

private theorem roots_eq {g h : Env} (look : SameLookup g.records h.records) (decl : g.caller = h.caller) :
    RootsMatch g s = RootsMatch h s := by
  unfold RootsMatch
  rw [look.roots]
  cases g; cases h; cases decl; rfl

/-- The original local declaration satisfies the signature in the checked
    record order. Physical homes, if present, must realize their projections. -/
theorem declaration_signature (done : checkDeclarations p locals mode = .ok out.records)
    (member : d ∈ locals.getD p.procs) (homes : Signature.Homes (env out d plan)) :
    Signature (env out d plan) := by
  have decl := (local_decl (declaration_local done member)).1
  obtain ⟨ps,ks,bound,y,n,exit_⟩ := decl_header decl
  have slots := decl_slots decl
  have lookup := declaration_lookup done
  refine ⟨ps,declaration_slots_distinct done member,ks,bound,y,n,exit_,?_⟩
  rintro ⟨s,i⟩ idx
  have found : d.slots[i]? = some s := List.mem_zipIdx_iff_getElem?.mp idx
  have mem := List.mem_of_getElem? found
  have typed := declaration_type done member mem
  rw [lookup.slot] at typed
  have roots := roots_match slots mem
  rw [roots_eq (g := declarationEnv p d) (h := env out d plan) lookup rfl] at roots
  refine ⟨typed,roots,homes _ idx,?_⟩
  dsimp only [env]
  by_cases first : i < d.args.length
  · simp only [if_pos first]
    rw [Proc.slots,List.getElem?_append_left first] at found
    obtain ⟨held,names,_⟩ := formal_roots slots (List.mem_of_getElem? found)
    exact ⟨fun h => held h.1 (Option.isNone_iff_eq_none.mp h.2),names⟩
  simp only [if_neg first]
  rw [Proc.slots,List.getElem?_append_right (by omega)] at found
  have valid := initial_locals slots s (List.mem_of_getElem? found)
  refine ⟨valid.live.symm,?_⟩
  cases source : s.byteSource with
  | none => simp
  | some b =>
    have bytes := valid.bytes (by rw [source]; rfl)
    have admitted := valid.admitted
    simp [source] at admitted
    simp [admitted,bytes,Ty.isByteView]

end Check
end Vive.Core
