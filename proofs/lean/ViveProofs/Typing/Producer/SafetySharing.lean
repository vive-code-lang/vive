-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.SafetyBanks

/-! Sharing of actual arguments during ordinary source reuse follows
    from the two read-only scans of the producer's safety graph. -/
namespace ViveProofs.Typing.Producer.SafetyAgreement
open Vive.Core Vive.Core.Typing
open KeyLower ScalarInputs
open ProcFlow (Visited)

theorem shape (src : Vive.Core.check raw = .ok p) (keep : sourceGraph? p all = .ok (some g)) :
    ∀ q ∈ g.procs, CodeShape q := by
  obtain ⟨_,made⟩ := check_bodies src
  exact fun q m => produced_code made ((sourceGraph_workers keep).2.2 q m).1

theorem input_scope (src : Vive.Core.check raw = .ok p) (keep : sourceGraph? p all = .ok (some g)) :
    ScalarScope g := by
  obtain ⟨_,made⟩ := check_bodies src
  have old := (sourceGraph_workers keep).2.2
  have mono : ∀ q ∈ g.procs, q.decl.params = [] := by
    intro q mem
    have ready := (old q mem).2
    simp only [reusableBody,Bool.and_eq_true,List.isEmpty_iff] at ready
    exact ready.1.1.1.1
  refine ⟨fun q mem leaf => made.concrete_body (old q mem).1 leaf (mono q mem),
    fun q mem _ => made.unlinked (old q mem).1,?_,fun q mem => produced_store made (old q mem).1⟩
  intro q mem leaf
  simpa [CodeShape,body,Option.isSome_iff_ne_none.mp leaf] using shape src keep q mem

private def Kept (g : Checked) (n : Notes) (key : Input) := ∃ held, key ∈ held ∧ Retains g n.active held

private theorem guard_ (src : Vive.Core.check raw = .ok p) (keep : sourceGraph? p all = .ok (some g))
    (align : Matches g s) (targets : Packages.Preparation.Targets g) (vis : Requirements.Visits g n)
    (read : Scanned s) (known : Packages.WorkerLookup.Exact g) (mem : q ∈ g.procs)
    (requested : key ∈ Contracts.guarded (env g q.decl plan)) : Kept g n key := by
  obtain ⟨_,_,_,required⟩ := read
  obtain ⟨r,match_,pair⟩ := align q mem
  have yes : key ∈ Contracts.guarded (env s r.decl plan) := by rw [←pair.decl]; exact requested
  have find_ : s.findProc? r.decl.name = some r := by rw [←pair.decl]; exact match_
  refine scalar align targets (input_scope src keep) (shape src keep) vis
    (guarded_lookup required find_ (findDecl?_member match_).1 yes) ?_
  have name : key.1 = q.decl.name := SharedProjection.head_ requested
  rw [name,known _ mem]
  rfl

private theorem argument (d : Proc) (p : Checked) (i : Nat) :
    ((ValueInputs.bodyScope d).slots.toArray[i]!).ty = (env p d plan).ty i := by
  rw [ValueInputs.body_type]
  cases h : d.slots[i]? <;> simp [env,Env.ty,Env.slot,getElem!_def,h]

private theorem repeat_ (src : Vive.Core.check raw = .ok p) (keep : sourceGraph? p all = .ok (some g))
    (align : Matches g s) (targets : Packages.Preparation.Targets g) (vis : Requirements.Visits g notes)
    (read : Scanned s) (methods_ : s.methods = g.methods) (member : q ∈ g.procs) (impl : q.LocalBody)
    (active : Visited q.code pc) (hit : q.code[pc]? = some (.step (.call name ts args ws) y z))
    (req : key ∈ repeated (.step (.call name ts args ws) y z)) : Kept g notes key := by
  have valid := targets q member impl _ _ ⟨pc,_,_,_,_,active,hit⟩
  have zero := (concrete_calls src keep targets member active hit).2
  obtain ⟨r,chosen,frame⟩ := align q member
  obtain ⟨m,_,at_⟩ := frame.scan _ _ active hit
  simp only [ReadMap.instruction,ViveProofs.Typing.Allocation.map_call] at at_
  obtain ⟨target,here⟩ := Option.isSome_iff_exists.mp valid.2
  obtain ⟨mapped,found,_⟩ := align _ (findDecl?_member here).1
  rw [(findDecl?_member here).2] at found
  simp only [repeated] at req
  split at req <;> try contradiction
  rename_i manyArgs
  obtain ⟨⟨slot,index⟩,pos,eq⟩ := List.mem_filterMap.mp req
  by_cases many : 1 < args.count slot <;> simp [repeatedSlots,many] at eq
  subst key
  obtain ⟨_,made⟩ := check_bodies src
  have old := ((sourceGraph_workers keep).2.2 q member).1
  rcases (produced_operator (plan:={}) made old hit).resolved with resolved | absent <;> try contradiction
  obtain ⟨_,_,app⟩ := resolved.1
  obtain ⟨_,len,scan,_⟩ := read
  have type_ := argument (plan:={}) q.decl p slot
  have body_type : ((ValueInputs.bodyScope r.decl).slots.toArray[slot]!).ty = (env p q.decl {}).ty slot := by rwa [←frame.decl]
  rcases app.repeated_type many with number | bytes
  · have scalar_ : ((ValueInputs.bodyScope r.decl).slots.toArray[slot]!).ty.isScalar := by rwa [body_type]
    have plan := repeated_plan s scan len (findDecl?_member chosen).1 at_ manyArgs pos many scalar_ found
    exact scalar align targets (input_scope src keep) (shape src keep) vis plan valid.2
  have byte : ((ValueInputs.bodyScope r.decl).slots.toArray[slot]!).ty.isByteView := by rwa [body_type]
  have plan := repeated_bank s scan len (findDecl?_member chosen).1 at_ manyArgs pos many byte (by simp [BankEffects.needsSelection,zero])
  exact bank src keep align targets methods_ (shape src keep) vis plan
    (target_byte keep (produced_byte made old hit pos bytes) valid)

theorem sharing {unit : Admission.Prepared} {n : Notes} (accepted : Vive.Core.check raw = .ok unit.checked)
    (stage : Admission.Safety unit s visits) (keep : sourceGraph? unit.checked all = .ok (some g))
    (targets : Packages.Preparation.Targets g) (vis : Requirements.Visits g n) (read : Scanned s) :
    Contracts.Shares g n.active (activeInputs g n) := by
  have align := safety accepted stage keep targets
  have known := (Packages.WorkerLookup.reused keep).1
  have tables := (methods stage).trans (selection_reused keep).methods.symm
  apply Contracts.Shares.collect
  apply (Contracts.all_roots (Kept g n)).mpr
  intro q mem
  refine ⟨fun _ use => guard_ accepted keep align targets vis read known mem use,?_⟩
  intro pc ins body_ active got key atom
  obtain ⟨_,_,_,_,_,rfl⟩ := SharedProjection.invoked (.inl atom)
  have impl : q.LocalBody := by simpa [body,CheckedProc.LocalBody] using body_
  have reach := vis _ mem pc impl active (Array.getElem?_eq_some_iff.mp got).1
  exact repeat_ accepted keep align targets vis read tables mem impl reach got atom

end ViveProofs.Typing.Producer.SafetyAgreement
