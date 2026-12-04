-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Replay.Routing

/-! The concrete image and the public value bindings are determined by
    the selected source declarations, even when unrelated declarations
    change their visibility, value parameters or explicit-fault status. -/
namespace ViveProofs.Packages.Replay
open Vive.Core KeyLower

abbrev Names := List (ProcInstance × String)

def numbered (entry : String) (all : List ProcInstance) :=
  all.mapIdx fun n i => (i,if i == Instances.concrete entry then entry else Naming.instanceName entry n)

theorem labels (h : ConcreteImage.build p entry all req imageLayout = .ok image) : image.named = numbered entry all := by
  obtain ⟨_,_,more⟩ := Result.bind_ok h
  obtain ⟨_,_,done⟩ := Result.bind_ok more
  cases done
  rfl

theorem originals : (numbered entry all).map Prod.fst = all := by apply List.ext_getElem <;> simp [numbered]

def excluded (p : Checked) := Std.HashSet.ofList ((p.procs.filter (·.excludesExplicitFault)).map (·.decl.name))

def marks (p : Checked) (named : Names) :=
  named.filterMap fun (i,s) => if (excluded p).contains i.name then some s else none

theorem bind_same {a : Result α} {f g : α → Result β} (next : ∀ x, a = .ok x → f x = g x) :
    (a >>= f) = (a >>= g) := by cases a with | error e => rfl | ok y => exact next y rfl

namespace Revision
variable (h : Revision p q reads)
include h

theorem excludes (hit : n ∈ reads) : (excluded p).contains n = (excluded q).contains n := by
  have group_ (p : Checked) : (excluded p).contains n ↔ ∃ b ∈ group p n, b.excludesExplicitFault := by
    simp [excluded,group,and_assoc,and_comm,and_left_comm]
  apply Bool.eq_iff_iff.mpr
  rw [group_,group_,h.reached _ hit]

theorem marked {named : Names} (within : Within (named.map Prod.fst) reads) : marks p named = marks q named := by
  apply choose_same
  rintro ⟨i,s⟩ member
  have n := within i (List.mem_map.mpr ⟨(i,s),member,rfl⟩)
  simp only [h.excludes n]

theorem concurrent {named : Names} (within : Within (named.map Prod.fst) reads) :
    KeyLower.concurrent p named = KeyLower.concurrent q named := by
  unfold KeyLower.concurrent
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  have eq (x : ProcInstance × String) (mem : x ∈ named) :=
    h.find (within x.1 (List.mem_map.mpr ⟨x,mem,rfl⟩))
  constructor <;> rintro ⟨⟨i,s⟩,mem,ok⟩ <;> refine ⟨(i,s),mem,?_⟩
  · rwa [←eq (i,s) mem]
  · rwa [eq (i,s) mem]

theorem names {named : Names} (cover : Instances.Covers p roots (named.map Prod.fst)) (within : Within (named.map Prod.fst) reads) (nameAt : Nat → String)
    (key : Keys.Kind → Ty → String) (imageLayout : ImageLayout := .entry) :
    named.mapM (fun (i,s) => KeyLower.clone p named nameAt i s key (imageLayout.clock p named)) =
      named.mapM (fun (i,s) => KeyLower.clone q named nameAt i s key (imageLayout.clock q named)) := by
  apply mapM_same
  rintro ⟨i,s⟩ member
  have eq : imageLayout.clock q named = imageLayout.clock p named := by
    cases imageLayout <;> simp only [ImageLayout.clock,h.concurrent within]
  rw [eq]
  exact h.clone cover within (List.mem_map.mpr ⟨(i,s),member,rfl⟩)

theorem image (cover : Instances.Covers p roots all) (within : Within all reads) : ConcreteImage.build p entry all req imageLayout = ConcreteImage.build q entry all req imageLayout := by
  have vis : Within ((numbered entry all).map Prod.fst) reads := by rw [originals]; exact within
  have full : Instances.Covers p roots ((numbered entry all).map Prod.fst) := by rw [originals]; exact cover
  have copy := h.names full vis (Naming.instanceName entry) (keySymbol entry req) imageLayout
  have flags := h.marked vis
  unfold marks excluded numbered Instances.concrete Naming.instanceName at flags
  unfold numbered Instances.concrete Naming.instanceName at copy
  unfold ConcreteImage.build
  dsimp only
  rw [copy,h.records,flags]

/-- A resident hint names a target only if it has a numbered instance.
    Bounds on a provider with no numbered instance cannot affect that hint. -/
theorem resident {named : Names} (within : Within (named.map Prod.fst) reads) (req : ProcInstance) (next : String → Option α) :
    ((p.selectMethod req).toOption >>= fun dst => named.lookup dst >>= next) =
      ((q.selectMethod req).toOption >>= fun dst => named.lookup dst >>= next) := by
  cases picked : p.methods.select req with
  | error e => simp only [Checked.selectMethod,←h.methods,picked,bind,Except.bind]
  | ok dst =>
    cases found : named.lookup dst with
    | some name =>
      have mark : dst ∈ named.map Prod.fst := by
        obtain ⟨l,r,split,_⟩ := List.lookup_eq_some_iff.mp found
        rw [split]; simp
      rw [h.target picked (within dst mark)]
    | none =>
      simp only [Checked.selectMethod,←h.methods,picked,bind,Except.bind]
      cases p.checkMethodBounds req dst <;> cases q.checkMethodBounds req dst <;>
        simp [Except.toOption,Option.bind,pure,Except.pure,found]

theorem generated (cover : Instances.Covers p start all) (within : Within all reads) :
    lowerInstances p entry all false roots imageLayout = lowerInstances q entry all false roots imageLayout := by
  unfold lowerInstances
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,pure_bind,←h.requests within]
  apply bind_same
  intro req _
  simp only [←h.image cover within]
  apply bind_same
  intro img made
  have vis : Within (img.named.map Prod.fst) reads := by rw [labels made,originals]; exact within
  simp only [h.residents,h.resident vis]

theorem specialize (scan : p.instancesFrom (roots.map Instances.concrete) = .ok all) (within : Within all reads) :
    p.specializeRoots roots imageLayout = q.specializeRoots roots imageLayout := by
  have next := h.search scan within
  have root (n) (wanted : n ∈ roots) := within (Instances.concrete n)
    ((Instances.covers scan).roots _ (List.mem_map.mpr ⟨n,wanted,rfl⟩))
  have cover := Instances.covers scan
  unfold Instances.concrete at scan next
  cases roots with
  | nil =>
    change Except.ok ({p with procs := []},[]) = _
    rw [h.reset]; rfl
  | cons n ns =>
    unfold Checked.specializeRoots
    dsimp only
    congr 1
    · apply forIn_same
      intro name hit
      have eq : p.procedure name = q.procedure name := h.find (root name hit)
      simp only [eq]
    · funext _
      simp only [scan,next,bind,Except.bind,h.source within,h.generated cover within]

theorem specialized (ran : p.specializeRoots roots imageLayout = .ok (graph,named)) (within : Within (Instances.inventory graph named) reads) :
    q.specializeRoots roots imageLayout = .ok (graph,named) := (h.specialize (Instances.specialized ran) within).symm.trans ran

end Revision
end ViveProofs.Packages.Replay
