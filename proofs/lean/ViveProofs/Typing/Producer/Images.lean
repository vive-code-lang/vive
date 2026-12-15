-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Code
import ViveProofs.Surface.RootSelection
import Vive.Compiler.Check
import ViveProofs.Typing.Producer.Clones
import Vive.Core.KeyLower.Homes
import ViveProofs.Diagnostics.KeySources.Generation

/-! Full signature and monomorphism of an image rechecked after
    specialization, including synthesized keys. -/
namespace ViveProofs.Typing.Producer.Images

open Vive.Core Vive.Core.Typing KeyLower Check.Homes Result

private def Header (d : Proc) := d.params = [] ∧ Clean d

private theorem blocks (args : Free xs) (locals : Free ys) :
    Header (Keys.fromBlocks name src xs ys outs parts_) := ⟨rfl,args,locals⟩

private theorem every {xs : List Slot} (ok : xs.all (·.placeHome.isNone)) : Free xs := by
  simpa only [Free,List.all_eq_true,Option.isNone_iff_eq_none] using ok

private theorem integer (k t name) : Header (Keys.integerTraversal k t name) := by
  unfold Keys.integerTraversal
  cases (t == Ty.word) <;> cases k <;> exact blocks (every rfl) (every rfl)

theorem keyHeader (h : Keys.generate rs wanted name = .ok out) (d) (mem : d ∈ out) : d.params = [] ∧ Clean d := by
  obtain ⟨_,_,made⟩ := (ViveProofs.Diagnostics.KeySources.generated h).member mem
  cases made with
  | pipeline => exact blocks (every rfl) (every rfl)
  | integer => exact integer ..
  | owner k | owned k | record k => cases k <;> exact blocks (every rfl) (every rfl)

theorem built_headers (made : ConcreteImage.build p name all wanted = .ok image) : Headers image.program := by
  obtain ⟨_,source,each⟩ := ConcreteImage.headers made
  intro d member
  rcases each d member with h|h
  · exact h
  · exact .inl (keyHeader source d h).1

theorem built (made : ConcreteImage.build p name all wanted = .ok image) (source : Clones.Sources p) : Inventory image.program.records image.program.procs := by
  obtain ⟨workers,each,rest⟩ := bind_ok made
  obtain ⟨helpers,produced,rest⟩ := bind_ok rest
  have original := keyHeader produced
  cases rest
  intro d member
  rcases List.mem_append.mp member with worker|helper
  · obtain ⟨_,selected,rfl⟩ := List.mem_map.mp worker
    obtain ⟨⟨_,_⟩,_,cloned⟩ := mapM_produced each selected
    have ready := Clones.cloned cloned source
    split <;> exact ready
  exact (original d helper).2.located

def Signatures (graph : Checked) := ∀ q ∈ graph.procs, ∀ plan, Signature (env graph q.decl plan)

open Reference.Typed (Monomorphic)

theorem rechecked (src : Clones.Sources p) (made : ConcreteImage.build p name all wanted = .ok image)
    (run : image.recheck = .ok checked) :
    Signatures checked ∧ Monomorphic checked := by
  have homes := built made src
  have types := built_headers made
  exact ⟨ConcreteImage.recheck_signatures run homes,fun _ h => image.recheck_parameters types run h⟩

theorem fromSource (src : check program = .ok p) (made : ConcreteImage.build p name all wanted = .ok image)
    (run : image.recheck = .ok checked) :
    Signatures checked ∧ Monomorphic checked :=
  rechecked (accepted src) made run

abbrev Concrete (graph : Checked) := Signatures graph ∧ Monomorphic graph

private theorem same (records_ : p.records = g.records) : Signature (env p d plan) ↔ Signature (env g d plan) := by
  cases p; cases g; dsimp only at records_; cases records_; rfl

private theorem public_ : Signature (env g (unhide q).decl plan) ↔ Signature (env g q.decl plan) := by rfl

theorem pruned (h : Pruned p g) (sig : Concrete p) : Concrete g := by
  constructor
  · intro q mem plan
    obtain ⟨v,inside,frame⟩ := h.worker mem
    rw [same h.1,←public_,frame.unhide,public_]
    exact sig.1 _ inside plan
  intro q mem
  obtain ⟨v,inside,frame⟩ := h.worker mem
  exact frame.signature.1.trans (sig.2 _ inside)

private theorem reuse (src : Signatures p) (hit : sourceGraph? p all = .ok (some g)) : Concrete g := by
  obtain ⟨records_,_,members⟩ := sourceGraph_workers hit
  refine ⟨fun q h plan => ?_,fun _ h => reusable_parameters (members _ h).2⟩
  rw [same records_]
  exact src _ (members _ h).1 plan

theorem paths {p : Checked} (ran : p.specializeRoots roots = .ok (g,named)) :
    g.procs = [] ∨ (∃ all, named = [] ∧ sourceGraph? p all = .ok (some g)) ∨
    ∃ root all wanted image checked, ConcreteImage.build p root all wanted = .ok image ∧
      image.recheck = .ok checked ∧ Pruned checked g := by
  cases roots with
  | nil => cases ran; exact .inl rfl
  | cons root rest =>
    obtain ⟨_,_,ran⟩ := bind_ok ran
    obtain ⟨all,_,ran⟩ := bind_ok ran
    obtain ⟨chosen,kept,ran⟩ := bind_ok ran
    cases chosen with
    | some _ => cases ran; exact .inr (.inl ⟨all,rfl,kept⟩)
    | none =>
      rcases lowerInstances_build ran with ⟨bad,_⟩|h
      · contradiction
      exact .inr (.inr ⟨root,all,h⟩)

theorem stages {p : Checked} (ran : p.specializeRoots roots = .ok (g,named)) :
    g.procs = [] ∨ (∃ all, sourceGraph? p all = .ok (some g)) ∨
    ∃ root all wanted image checked, ConcreteImage.build p root all wanted = .ok image ∧
      image.recheck = .ok checked ∧ Pruned checked g := by
  rcases paths ran with none_|⟨all,_,h⟩|h
  · exact .inl none_
  · exact .inr (.inl ⟨all,h⟩)
  exact .inr (.inr h)

/-- Monomorphism also holds for inputs linked from checked package members. -/
theorem specialized_monomorphic {p : Checked}
    (ran : p.specializeRoots roots = .ok (g,named)) : Monomorphic g := by
  rcases stages ran with empty|⟨_,reuse_⟩|⟨_,_,_,img,_,made,again,cut⟩
  · simp [Monomorphic,empty]
  · exact fun _ h => reusable_parameters ((sourceGraph_workers reuse_).2.2 _ h).2
  intro q mem
  obtain ⟨_,hit,frame⟩ := cut.worker mem
  exact frame.signature.1.trans (img.recheck_parameters (built_headers made) again hit)

/-- Specialization of
    any number of roots from an admitted source issues only monomorphic
    declarations satisfying the full signature in their new graph. -/
theorem specialized (checked : check raw = .ok p)
    (ran : p.specializeRoots roots = .ok (g,named)) : Concrete g := by
  rcases stages ran with empty|⟨_,kept⟩|⟨_,_,_,_,_,made,again,cut⟩
  · simp [Concrete,Signatures,Monomorphic,empty]
  · exact reuse (check_signatures checked) kept
  exact pruned cut (fromSource checked made again)

theorem selected (checked : check raw = .ok p)
    (ran : p.reachableNamed root = .ok (g,named)) : Concrete g :=
  specialized checked ((Surface.RootSelection.singleton_iff p root).mpr ran)

/-- Every specialized graph produced from accepted files is concrete. -/
def CompilerLaw := ∀ files cfg p, Vive.Compiler.fromFiles files cfg = .ok p →
  ∀ roots g names, p.specializeRoots roots = .ok (g,names) → Concrete g

theorem files : CompilerLaw := by
  intro f cfg p done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  exact fun _ _ _ run => specialized done run

end ViveProofs.Typing.Producer.Images
