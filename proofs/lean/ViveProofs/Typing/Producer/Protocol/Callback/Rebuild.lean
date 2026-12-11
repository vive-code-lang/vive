-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Callback.Admission
import ViveProofs.Typing.Producer.Images

/-! The key library is read from lexical declarations. Both cloned and synthesized workers retain the lexical provider invariants through rechecking and pruning. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

namespace Callback

open KeyLower Result Diagnostics.KeySources

namespace Claim

variable {claim : Claim}

private theorem blocks : claim.Holds (Keys.fromBlocks name src xs ys outs parts_) := ordinary rfl rfl rfl rfl

private theorem derived (lib : claim.Inputs source.procs) (made : Derived source rs name rename req q) : claim.Holds q := by
  cases made with
  | owned kind part t _ =>
    unfold Keys.owned
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | apply blocks | split
  | integer kind domain =>
    unfold Keys.integerTraversal
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | apply blocks | split
  | record kind sym ts found =>
    unfold Keys.recordTraversal
    dsimp only [Id.run,bind,pure,Id.instMonad]
    repeat' first | apply blocks | split
  | @template d kind ty h =>
    have ok := lib _ (List.mem_of_find?_eq_some h)
    refine move ok id (fun a=>⟨a.1,?_,a.2.2⟩)
    intro ext
    obtain ⟨args,locals⟩ := a.2.1 ext
    refine ⟨?_,locals⟩
    simp only [Diagnostics.KeySources.worker]
    split
    · cases xs : d.args with
      | nil => simp [Clear]
      | cons s rest =>
        rw [xs] at args
        exact List.forall_mem_cons.mpr (List.forall_mem_cons.mp args)
    exact args

private theorem helpers (made : Keys.generate rs needs_ gen aux = .ok out) : claim.Inputs out := by
  rcases generated made with ⟨_,rfl⟩|⟨src,parse_,built⟩
  · simp [Claim.Inputs]
  have lib : claim.Inputs (Keys.recipes src.program).procs := by
    intro d mem
    obtain ⟨origin,hit,rfl⟩ := List.mem_map.mp mem
    exact mapped (file (claim:=claim) parse_ origin hit) _ _ (fun _ => rfl) (fun _ => rfl)
  intro p mem
  rcases built.member mem with ⟨_,_,h⟩ | ⟨d,member,rfl⟩
  · exact derived lib h
  exact lib d member

private theorem clones {p : CheckedProc} (ok : claim.Holds p.decl) (bindings : List (String × Ty)) :
    claim.Holds {p.decl with
      args := p.decl.args.map (fun s=>{s with ty := s.ty.subst bindings})
      locals := p.decl.locals.map (fun s=>{s with ty := s.ty.subst bindings})} :=
  mapped ok _ _ (fun _=>rfl) (fun _=>rfl)

private theorem cloned (src : claim.Issued p) (read : clone (.build p syms gen) nm inst key = .ok dst) : claim.Holds dst := by
  unfold clone at read
  obtain ⟨q,hit,read⟩ := bind_ok read
  have orig := src q (procedure_member hit)
  let bindings := q.decl.params.zip inst.types
  let set := fun s : Slot => {s with ty := s.ty.subst bindings}
  dsimp only at read
  split at read
  · rename_i native
    obtain ⟨_,cb,read⟩ := bind_ok read
    cases read
    refine move orig ?_ ?_
    · intro p leaf
      have no := p (Claim.same rfl leaf)
      simp [no,Option.mapM,pure,Except.pure] at cb
      exact cb.symm
    intro h
    have copied := h.map set id (fun _=>rfl) (fun _=>rfl)
    rw [List.map_id] at copied
    exact copied
  rename_i leaf
  have local_ : q.decl.nativeLeaf = none := by simpa using leaf
  simp only [pure_bind] at read
  split at read
  · cases read; exact orig
  obtain ⟨rows,visits,read⟩ := bind_ok read
  by_cases method : q.decl.isMethod
  · have empty : rows = [] := by
      cases rows with
      | nil => rfl
      | cons hd tail =>
        obtain ⟨ins,pc⟩ := hd
        have no := ((CheckedProc.reachable_iff visits).mp List.mem_cons_self).1.2
        rw [method] at no
        cases no
    rw [empty] at read
    cases read
    exact clones orig bindings
  obtain ⟨⟨_,_,_⟩,_,read⟩ := bind_ok read
  cases read
  refine move orig id ?_
  intro h
  refine Authored.local_ ?_ ?_ ?_
  · exact local_
  · exact Bool.eq_false_iff.mpr method
  exact h.not_transport local_

theorem built (src : claim.Issued p) (h : ConcreteImage.build p key all needs_ = .ok image) :
    claim.Inputs image.program.procs := by
  obtain ⟨workers,each,h⟩ := bind_ok h
  obtain ⟨generated_,emit,h⟩ := bind_ok h
  have lib := helpers (claim:=claim) emit
  cases h
  intro d mem
  rcases List.mem_append.mp mem with worker|helper_
  · obtain ⟨_,picked,rfl⟩ := List.mem_map.mp worker
    obtain ⟨⟨_,_⟩,_,made⟩ := mapM_produced each picked
    have lemma_ := cloned src made
    split <;> exact lemma_
  exact lib _ helper_

end Claim

theorem built (src : Providers p) (h : ConcreteImage.build p key all needs_ = .ok image) :
    Declared image.program.procs := Claim.built (claim:=.callback) src h

theorem excluded (src : Unsuppressed p) (h : ConcreteImage.build p key all needs_ = .ok image) : image.excludedFaults = {} := by
  have empty : p.procs.filter (·.excludesExplicitFault) = [] := by
    simpa only [List.filter_eq_nil_iff,Bool.not_eq_true] using src
  obtain ⟨_,_,h⟩ := bind_ok h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  have absent (ys : List (ProcInstance × String)) : ys.filterMap (fun _ => (none : Option String)) = [] := by
    exact List.filterMap_eq_nil_iff.mpr (fun _ _=>rfl)
  simp [empty,absent]

theorem rechecked (src : Recorded p) (h : ConcreteImage.build p key all needs_ = .ok image)
    (recheck_ : image.recheck = .ok g) : Recorded g := by
  obtain ⟨_,made⟩ := image.recheck_bodies recheck_
  rw [excluded src.faults h] at made
  exact recorded made (built src.providers h)

private theorem unchanged (sh : Rescoped a q) (keep : Provider a.decl ∧ a.excludesExplicitFault = false) :
    Provider q.decl ∧ q.excludesExplicitFault = false := by induction sh <;> assumption

theorem pruned (src : Recorded p) (cut : Pruned p g) : Recorded g := by
  have both q (m : q ∈ g.procs) : Provider q.decl ∧ q.excludesExplicitFault = false := by
    obtain ⟨_,h,sh⟩ := cut.worker m
    exact unchanged sh ⟨src.providers _ h,src.faults _ h⟩
  exact ⟨fun q m => (both q m).1,fun q m => (both q m).2⟩

theorem Recorded.selected (ok : Recorded p) (run : p.specializeRoots roots = .ok (g,labels)) : Recorded g := by
  rcases Images.stages run with empty | ⟨_,use_⟩ | ⟨_,_,_,_,_,build_,check_,cut⟩
  · constructor <;> simp [Providers,Unsuppressed,empty]
  · have same := (sourceGraph_workers use_).2.2
    exact ⟨fun q m=>ok.providers _ (same q m).1,fun q m=>ok.faults _ (same q m).1⟩
  exact pruned (rechecked ok build_ check_) cut

theorem Lexical.rechecked (src : Lexical p) (h : ConcreteImage.build p key all needs_ = .ok image)
    (run : image.recheck = .ok g) : Lexical g := by
  obtain ⟨_,made⟩ := image.recheck_bodies run
  exact ⟨Callback.rechecked src.toRecorded h run,
    Claim.providers made (Claim.built (claim:=.authored) src.headers h)⟩

theorem Lexical.selected (ok : Lexical p) (run : p.specializeRoots roots = .ok (g,labels)) : Lexical g := by
  refine ⟨ok.toRecorded.selected run,?_⟩
  rcases Images.stages run with empty | ⟨_,use_⟩ | ⟨_,_,_,_,_,build_,check_,cut⟩
  · simp [empty]
  · exact fun q m=>ok.headers _ ((sourceGraph_workers use_).2.2 q m).1
  intro q mem
  obtain ⟨_,hit,sh⟩ := cut.worker mem
  have hdr := (ok.rechecked build_ check_).headers _ hit
  have same := congrArg (fun w : CheckedProc => Authored w.decl) sh.unhide
  exact same.mpr hdr

end Callback
end ViveProofs.Typing.Producer.Protocol
