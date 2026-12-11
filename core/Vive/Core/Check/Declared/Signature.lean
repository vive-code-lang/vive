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

/-- Slot types and declared origins follow from source validation,
    independently of the physical place annotations. -/
def Claims (g : Env) :=
  (∀ s ∈ g.caller.slots, SlotType g.records g.caller.params s.ty ∧ RootsMatch g s) ∧
  (∀ s ∈ g.caller.args, ∀ n ∈ s.roots, n ∈ g.caller.args.map (·.name)) ∧
  (∀ s ∈ g.caller.locals, s.ty.scopedRoots? g.records = none → s.origins = none ∨ s.localWindow g.caller.args g.caller.locals) ∧
  (g.caller.slots.map (·.name)).Nodup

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
  exact Identifier.distinct_iff.mp ok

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
  obtain ⟨_,exits,_⟩ := bind_ok exits
  have all : ∀ names ∈ [d.yes,d.no], names.Nodup ∧ ∀ n ∈ names, n ∈ d.args.map (·.name) := by
    refine each exits ?_
    intro names _ _ step
    obtain ⟨_,unique,step⟩ := bind_ok step
    obtain ⟨_,tested,step⟩ := bind_ok step
    refine ⟨⟨_,(Except.ok.inj step).symm⟩,Identifier.distinct_iff.mp unique,?_⟩
    intro name mem
    exact List.contains_iff_mem.mp (allowable tested name mem)
  obtain ⟨yes,left⟩ := all d.yes (by simp)
  obtain ⟨no,right⟩ := all d.no (by simp)
  exact ⟨params form,Identifier.distinct_iff.mp keys,by simpa using allowable bound,yes,no,List.forall_mem_append.mpr ⟨left,right⟩⟩

theorem decl_slots (checked : checkDecl p d concrete = .ok ()) : checkSlotDeclarations p d = .ok () := by
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,_,checked⟩ := bind_ok checked
  obtain ⟨_,slot,_⟩ := bind_ok checked
  exact slot

/-- Only a vacant local may hold a partially initialized array. -/
theorem prefix_local (ok : checkDecl p d mode = .ok ()) (mem : s ∈ d.slots)
    (ty : s.ty = .arrayPrefix n t) : s ∈ d.locals ∧ s.live = false := by
  rcases List.mem_append.mp mem with arg | local_
  · unfold checkDecl at ok
    iterate 6 obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨_,args,_⟩ := bind_ok ok
    have complete : ∀ a ∈ d.args, a.ty ≠ .arrayPrefix n t := by
      refine each args ?_
      intro a _ _ step
      obtain ⟨_,checked,step⟩ := bind_ok step
      split at step <;> try contradiction
      exact ⟨⟨_,(Except.ok.inj step).symm⟩,fun eq => by rw [eq] at checked; contradiction⟩
    exact (complete s arg ty).elim
  have init := initial_locals (decl_slots ok) s local_
  refine ⟨local_,init.live.trans ?_⟩
  apply Bool.eq_false_iff.mpr
  intro bytes
  rw [init.bytes bytes] at ty
  contradiction

theorem roots_eq {g h : Env} (look : SameLookup g.records h.records) (decl : g.caller = h.caller) :
    RootsMatch g s = RootsMatch h s := by
  unfold RootsMatch
  rw [look.roots]
  simp only [Proc.regionLender,look.windowOwner]
  cases g; cases h; cases decl; rfl

private theorem growth (ok : checkIssued p d xs = .ok ()) :
    (xs = [] ∨ (d.slots.map (·.name)).Nodup) ∧
    ∀ s ∈ xs, SlotType p.records d.params s.ty ∧ RootsMatch (declarationEnv p d) s ∧ InitialLocal p.records d s := by
  unfold checkIssued at ok
  split at ok
  · rename_i empty
    simp only [List.isEmpty_iff] at empty
    simp [empty]
  simp only [pure_bind] at ok
  obtain ⟨_,names,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,positions,ok⟩ := Result.bind_ok ok
  obtain ⟨_,locals,ok⟩ := Result.bind_ok ok
  refine ⟨.inr (Identifier.distinct_iff.mp names),fun s mem => ?_⟩
  have ready := initial_checked locals s mem
  have typed := forM_ok ok mem
  exact ⟨slot_type (Result.of_mapError typed),local_roots_match positions mem ready,ready⟩

private theorem shared_anchor {n : String} {t : Ty} (xs ys : List Slot)
    (hit : (xs.find? (·.name == n)).any (·.ty == t.anchorView)) :
    ((xs ++ ys).find? (·.name == n)).any (·.ty == t.anchorView) := by
  rw [List.find?_append]
  cases h : xs.find? (·.name == n) <;> simp [h] at hit ⊢
  exact hit

private theorem retain_window {s : Slot} {d : Proc} (xs : List Slot) (h : s.localWindow d.args d.locals) :
    s.localWindow d.args (d.locals ++ xs) := by
  simp only [Slot.localWindow, Bool.and_eq_true, List.all_eq_true, List.any_append, Bool.or_eq_true] at h ⊢
  exact ⟨h.1, fun n here => (h.2 n here).imp_right (fun k => ⟨k.1,.inl k.2⟩)⟩

private theorem retained_roots (xs : List Slot) (h : RootsMatch (declarationEnv p d) s) :
    RootsMatch (declarationEnv p {d with locals := d.locals ++ xs}) s := by
  unfold RootsMatch at h ⊢
  dsimp only [declarationEnv,env] at *
  have shared (n : String) (t : Ty) (ok : (d.slots.find? (·.name == n)).any (·.ty == t.anchorView)) :
      ((({d with locals := d.locals ++ xs} : Proc).slots).find? (·.name == n)).any (·.ty == t.anchorView) := by
    change ((d.args ++ (d.locals ++ xs)).find? (·.name == n)).any (·.ty == t.anchorView)
    rw [←List.append_assoc]
    exact shared_anchor d.slots xs ok
  cases eq : s.ty.scopedRoots? p.records <;> rw [eq] at h
  · intro declared
    obtain ⟨kind,empty,plain,role⟩ := h declared
    exact ⟨kind,empty,plain,role.imp_right (retain_window xs)⟩
  rename_i roots
  cases roots with
  | single t =>
    obtain ⟨n,get,match_⟩ := h
    exact ⟨n,get,shared n t match_⟩
  | pair l r =>
    obtain ⟨ns,get,left,right⟩ := h
    exact ⟨ns,get,shared ns.1 l left,shared ns.2 r right⟩

theorem claims_append (checked : checkDeclarations p ds mode = .ok out.records)
    (member : d ∈ ds.getD p.procs) (xs : List Slot)
    (ok : checkIssued p {d with locals := d.locals ++ xs} xs = .ok ()) :
    Signature.Claims (env out {d with locals := d.locals ++ xs} plan) := by
  let e := {d with locals := d.locals ++ xs}
  have old := decl_slots (local_decl (declaration_local checked member)).1
  obtain ⟨names,added⟩ := growth ok
  have distinct : (e.slots.map (·.name)).Nodup := by
    rcases names with rfl|ok
    · simpa [e] using declaration_slots_distinct checked member
    · exact ok
  have lookup := declaration_lookup checked
  refine ⟨?_,?_,?_,distinct⟩
  · intro s exists_
    change s ∈ e.slots at exists_
    have in_ : s ∈ d.slots ∨ s ∈ xs := by simpa [e,Proc.slots,or_assoc] using exists_
    change SlotType out.records d.params s.ty ∧ RootsMatch (env out e plan) s
    rw [←lookup.slot,←roots_eq (g := declarationEnv p e) (h := env out e plan) lookup rfl]
    rcases in_ with before|after
    · exact ⟨declaration_type checked member before,retained_roots xs (roots_match old before)⟩
    obtain ⟨typed,roots,_⟩ := added s after
    exact ⟨typed,roots⟩
  · intro s arg n root
    obtain ⟨target,mem,name,_⟩ := (formal_roots old arg).2.1 n root
    exact List.mem_map.mpr ⟨target,mem,name⟩
  intro s in_ plain
  change s.ty.scopedRoots? out.records = none at plain
  rw [←lookup.roots] at plain
  rcases List.mem_append.mp in_ with before|after
  · exact ((initial_locals old s before).origin plain).imp_right (retain_window xs)
  exact (added s after).2.2.origin plain

theorem signature_append (checked : checkDeclarations p ds mode = .ok out.records)
    (member : d ∈ ds.getD p.procs) (xs : List Slot)
    (ok : checkIssued p {d with locals := d.locals ++ xs} xs = .ok ())
    (homes : Signature.Homes (env out {d with locals := d.locals ++ xs} plan)) :
    Signature (env out {d with locals := d.locals ++ xs} plan) := by
  let e := {d with locals := d.locals ++ xs}
  have valid := (local_decl (declaration_local checked member)).1
  obtain ⟨ps,ks,scope,y,n,exits⟩ := decl_header valid
  have old := decl_slots valid
  have added := (growth ok).2
  obtain ⟨slots,_,_,distinct⟩ := claims_append (plan:=plan) checked member xs ok
  refine ⟨ps,distinct,ks,scope,y,n,exits,?_⟩
  rintro ⟨s,i⟩ idx
  have found : e.slots[i]? = some s := List.mem_zipIdx_iff_getElem?.mp idx
  obtain ⟨typed,roots⟩ := slots _ (List.mem_of_getElem? found)
  refine ⟨typed,roots,homes _ idx,?_⟩
  dsimp only [env]
  by_cases first : i < d.args.length
  · simp only [if_pos first]
    change (d.args ++ e.locals)[i]? = some s at found
    rw [List.getElem?_append_left first] at found
    obtain ⟨held,refs,_⟩ := formal_roots old (List.mem_of_getElem? found)
    exact ⟨fun h => held h.1 (Option.isNone_iff_eq_none.mp h.2),refs⟩
  simp only [if_neg first]
  change (d.args ++ (d.locals ++ xs))[i]? = some s at found
  rw [List.getElem?_append_right (by omega)] at found
  have initial : InitialLocal p.records e s := by
    rcases List.mem_append.mp (List.mem_of_getElem? found) with before|after
    · let src := initial_locals old s before
      exact ⟨fun h => (src.origin h).imp_right (retain_window xs),src.live,src.admitted,src.bytes⟩
    · exact (added s after).2.2
  refine ⟨initial.live.symm,?_⟩
  cases source : s.byteSource with
  | none => simp
  | some b =>
    have bytes := initial.bytes (by rw [source]; rfl)
    have admitted := initial.admitted
    simp [source,e] at admitted
    simp [admitted,bytes,Ty.isByteView]

/-- The original local declaration satisfies the signature in the checked
    record order. Physical homes, if present, must realize their projections. -/
theorem declaration_signature (done : checkDeclarations p locals mode = .ok out.records)
    (member : d ∈ locals.getD p.procs) (homes : Signature.Homes (env out d plan)) :
    Signature (env out d plan) := by
  have plain : ({d with locals := d.locals ++ []} : Proc) = d := by simp
  simpa only [plain] using signature_append done member [] rfl (by rwa [plain])

end Check
end Vive.Core
