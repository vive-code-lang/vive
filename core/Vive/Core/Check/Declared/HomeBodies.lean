-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.HomeCalls
import Vive.Core.Check.Frames

/-! Body elaboration extends the physical frame. Each published projection
    points into its earlier parent and has its declared field type. -/
namespace Vive.Core.Check.Homes
open Elaboration Typing Result

abbrev cells (d : Proc) := d.slots.map cell

theorem scope_cells (d : Proc) : frame (ValueInputs.bodyScope d).slots.toArray = cells d := by
  have same := congrArg (List.map cell) (Admission.bodyScope_layout d)
  have single (s : Slot) : cell (Admission.home s) = cell s := by
    unfold Admission.home Admission.unpool
    split <;> rfl
  simp only [Admission.layout,List.map_map,Function.comp_def,single] at same
  exact same

theorem suffix (xs : List Slot) (ys : Array Slot) (h : xs.map cell <+: frame ys) :
    (xs ++ (ys.extract xs.length ys.size).toList).map cell = frame ys := by
  have left := List.prefix_iff_eq_take.mp h
  simp only [List.length_map] at left
  rw [Array.toList_extract,List.extract,List.take_of_length_le (by simp)]
  rw [List.map_append,List.map_drop,left]
  exact List.take_append_drop ..

private theorem matches_ (m : Admission.MatchFrame d q) : Appends rs d.layoutSite (cells d) (cells q) := by
  obtain ⟨extra,locals,none_⟩ := m.locals
  have args : q.args = d.args := by have h := congrArg Proc.args m.header; exact h
  rw [show cells q = cells d ++ extra.map cell by simp [cells,Proc.slots,locals,args,List.append_assoc]]
  exact Appends.plain _ _ (List.forall_mem_map.mpr none_)

theorem prepared (src : Admission.MatchFrame before d) (orig : matchesV.originals d = before.locals)
    (ran : Elaboration.prepare p scope methods d matchesV = .ok built) :
    Appends p.records before.layoutSite (cells before) (cells built.decl) {} built.places := by
  have old := matches_ (rs := p.records) src
  unfold Elaboration.prepare at ran
  split at ran
  · simp only [pure_bind] at ran
    obtain ⟨⟨b,starts⟩,input,ran⟩ := bind_ok ran
    obtain ⟨_,_,ran⟩ := bind_ok ran
    cases ran
    have added := lines input
    have origin : d.layoutSite = before.layoutSite := by have h := congrArg Proc.layoutSite src.header; exact h
    have args : d.args = before.args := by have h := congrArg Proc.args src.header; exact h
    rw [scope_cells,origin] at added
    have ready := old.trans added
    let xs := d.args ++ matchesV.originals d
    change Appends _ _ _ ((d.args ++ (matchesV.originals d ++ (b.slots.extract xs.length b.slots.size).toList)).map cell) {} b.plan
    dsimp only [xs]
    rw [orig,args,←List.append_assoc]
    rw [show before.args ++ before.locals = before.slots from rfl,suffix _ _ ready.pref]
    exact ready
  cases ran
  exact old

private theorem same (eq : Admission.frameContract a = Admission.frameContract b) : cells a = cells b :=
  by have h := congrArg cells eq; exact h

theorem placed_cells (p : Program) (scope : ProcedureScope) (out : Elaboration.Body) (code : Array Instr) :
    cells (PlaceOperands.lower out.places scope (Admission.resolution p scope out).decl code).1 =
      cells out.decl := by
  let expanded := expandRefusals out.decl
  let resolved := {expanded with
    args := expanded.args.map (Slot.resolveUses p.records)
    locals := expanded.locals.map (Slot.resolveUses p.records)}
  have uses : cells resolved = cells expanded := by
    simp only [resolved,cells,Proc.slots,List.map_append,List.map_map,Function.comp_def]
    rfl
  change cells (PlaceOperands.lower out.places scope resolved code).1 = _
  rw [same Admission.placed_frame,uses,same (Admission.expanded_frame (d := out.decl))]

theorem resolve (hit : Admission.resolveBody p scope methods d = .ok b) :
    Appends p.records d.layoutSite (cells d) (cells b.decl) := by
  unfold Admission.resolveBody at hit
  by_cases leaf : d.nativeLeaf.isSome || d.isMethod
  · simp only [if_pos leaf] at hit
    repeat' split at hit
    all_goals cases Except.ok.inj hit; exact .refl _
  simp only [if_neg leaf,pure_bind] at hit
  obtain ⟨sent,dispatched,hit⟩ := bind_ok hit
  obtain ⟨⟨mat,results⟩,value,hit⟩ := bind_ok hit
  obtain ⟨out,ready,hit⟩ := bind_ok hit
  obtain ⟨code,_,hit⟩ := bind_ok hit
  obtain ⟨m,orig⟩ := Admission.matched_frame value
  have done := (prepared m orig ready).frames
  have sent_ := Admission.dispatch_frame dispatched
  have origin : sent.layoutSite = d.layoutSite := by have h := congrArg Proc.layoutSite sent_; exact h
  rw [origin,same sent_] at done
  cases Except.ok.inj hit
  change Appends _ _ _ (cells (PlaceOperands.lower (scope.apply out).places scope
    (Admission.resolution p scope (scope.apply out)).decl code).1)
  rw [placed_cells]
  exact done

theorem Valid.transfer (look : SameLookup rs ts) (ok : Valid rs origin xs) : Valid ts origin xs := by
  have f : field ts origin = field rs origin := by
    funext ty i
    unfold field Env.projectField Env.record
    simp only [env,show findDecl? ts Record.name = findDecl? rs Record.name from look.symm]
  simpa only [Valid,read,f] using ok

private theorem normalized (d : Proc) : cells (Signature.frame d) = cells d := by
  simp only [cells,Proc.slots,Signature.frame,List.map_append,List.map_map,Function.comp_def]
  rfl

theorem retained {o : Admission.Origin} (made : o.Frame q (o.candidate b)) : cells q.decl = cells b.decl := by
  simpa only [normalized] using congrArg cells made.signature_frame

theorem Agrees.from_cells {g : Env} {rs : List Record} {origin : LayoutSite} (lookup : SameLookup rs g.records)
    (where_ : origin = g.caller.layoutSite) (cells_ : xs = frame g.slots) : Agrees rs origin xs g := by
  subst xs
  refine ⟨lookup,where_,?_⟩
  intro i c hit
  simp only [frame,List.getElem?_map,Array.getElem?_toList] at hit
  obtain ⟨v,present,rfl⟩ := Option.map_eq_some.mp hit
  exact ⟨(Array.getElem?_eq_some_iff.mp present).1,by simp [Env.ty,Env.slot,present]⟩

theorem produced {o : Admission.Origin} (ok : o.Produces program mode excluded p)
    (base : ∀ d ∈ o.source.procs, Valid o.source.records d.layoutSite (cells d))
    (mem : q ∈ p.procs) : Signature.Homes (env p q.decl plan) := by
  obtain ⟨d,member,b,body,same⟩ := ok.frame mem
  have done := (resolve body).keeps (base d member)
  have shape := same.signature_frame
  have frame_ := retained same
  have header := congrArg Proc.layoutSite (Admission.resolveBody_contract body)
  have orig : (Admission.declaredContract o.source.records d).layoutSite = d.layoutSite := by
    unfold Admission.declaredContract
    split <;> rfl
  have eq : q.decl.layoutSite = d.layoutSite := (congrArg Proc.layoutSite shape).trans (header.trans orig)
  have rs : o.raw.records = p.records := by rw [ok.image,Methods.inherit_records,ByteLiterals.intern_records]
  have lookup := declaration_lookup ok.declarations
  rw [rs] at lookup
  apply (valid_iff _).mp
  change Valid p.records q.decl.layoutSite (cells q.decl)
  rw [frame_,eq]
  exact done.transfer lookup

end Vive.Core.Check.Homes
