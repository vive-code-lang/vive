-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Callback.Admission
import ViveProofs.Typing.Producer.Images

/-! Cloned and synthesized workers retain the lexical provider invariants through rechecking and pruning. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

namespace Callback

open KeyLower Result Diagnostics.KeySources

namespace Claim

variable {claim : Claim}

private theorem blocks : claim.Holds (Keys.fromBlocks name src kind ty dstName ys parts_) := ordinary rfl rfl rfl rfl

private theorem keys (made : Keys.generate rs needs_ gen = .ok out) : claim.Inputs out := by
  intro p mem
  obtain ⟨_,_,h⟩ := (generated made).member mem
  cases h <;> exact blocks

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
  have lib := keys (claim:=claim) emit
  cases h
  intro d mem
  rcases List.mem_append.mp mem with worker|key_
  · obtain ⟨_,picked,rfl⟩ := List.mem_map.mp worker
    obtain ⟨⟨_,_⟩,_,made⟩ := mapM_produced each picked
    have lemma_ := cloned src made
    split <;> exact lemma_
  exact lib _ key_

end Claim

theorem built (src : Providers p) (h : ConcreteImage.build p key all needs_ = .ok image) :
    Declared image.program.procs := Claim.built (claim:=.callback) src h

theorem rechecked (src : Providers p) (h : ConcreteImage.build p key all needs_ = .ok image)
    (recheck_ : image.recheck = .ok g) : Providers g := by
  obtain ⟨_,made⟩ := image.recheck_bodies recheck_
  exact providers made (built src h)

theorem pruned (src : Providers p) (cut : Pruned p g) : Providers g := by
  intro q m
  obtain ⟨w,h,sh⟩ := cut.worker m
  have same := congrArg (fun w : CheckedProc => Provider w.decl) sh.unhide
  exact same.mpr (src w h)

theorem Providers.selected (ok : Providers p) (run : p.specializeRoots roots = .ok (g,labels)) : Providers g := by
  rcases Images.stages run with empty | ⟨_,use_⟩ | ⟨_,_,_,_,_,build_,check_,cut⟩
  · simp [Providers,empty]
  · exact fun q m => ok _ ((sourceGraph_workers use_).2.2 q m).1
  exact pruned (rechecked ok build_ check_) cut

theorem Lexical.rechecked (src : Lexical p) (h : ConcreteImage.build p key all needs_ = .ok image)
    (run : image.recheck = .ok g) : Lexical g := by
  obtain ⟨_,made⟩ := image.recheck_bodies run
  exact ⟨Callback.rechecked src.providers h run,
    Claim.providers made (Claim.built (claim:=.authored) src.headers h)⟩

theorem Lexical.selected (ok : Lexical p) (run : p.specializeRoots roots = .ok (g,labels)) : Lexical g := by
  refine ⟨ok.providers.selected run,?_⟩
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
