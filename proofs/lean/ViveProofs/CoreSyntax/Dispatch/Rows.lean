-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Dispatch
import ViveProofs.CoreSyntax.Dispatch.Syntax
import ViveProofs.CoreSyntax.Protocol.Cut
import ViveProofs.Packages.Resolution.Frame

/-! Symbolic blocks of an indexed call. Every case has an equality
    test and a structured invocation at the source location. The
    miss falls through to the next test or to the invalid-index edge. -/
namespace ViveProofs.CoreSyntax.Dispatch
open Vive.Core
open Vive.Core.Check.Dispatch (Block labels expand)
open Vive.Source (Dispatch)
open Vive.Std.Primitives (grantCut?)
open Header (bind_iff)

abbrev Grant := Option IR.GrantCut

def testName (pc i : Nat) := s!"dispatch {pc} test {i}"
def armName (pc i : Nat) := s!"dispatch {pc} arm {i}"
def next (d : Dispatch) (pc i : Nat) :=
  if i+1 == d.targets.length then (labels pc d.transfer).2.2 else testName pc (i+1)

def test (d : Dispatch) (pc : Nat) (site : Line) (i : Nat) : Block site.location :=
  ⟨testName pc i,{site with content := ["eq",d.tag,toString i,"->",armName pc i,next d pc i]},rfl⟩

def invocation (d : Dispatch) (pc : Nat) (target : String) : Vive.Source.Invocation :=
  let (yes,no,_) := labels pc d.transfer
  ⟨target,d.transfer.binding,.branch yes no⟩

def arm (d : Dispatch) (pc : Nat) (site : Line) (cut : Grant) (name : String) (i : Nat) : Block site.location :=
  ⟨armName pc i,{site with content := .invoke (invocation d pc name),grantCut := cut,tailCall := d.transfer.isTail},rfl⟩

def casesOf (d : Dispatch) (pc : Nat) (site : Line) (cut : Grant) (arms : List (String × Nat)) :=
  arms.flatMap (fun (name,i) => [test d pc site i, arm d pc site cut name i])

def returns (d : Dispatch) (pc : Nat) (site : Line) : List (Block site.location) :=
  let (yes,no,_) := labels pc d.transfer
  if d.transfer.isTail then
    [⟨yes,{site with content := ["return","ok"]},rfl⟩,⟨no,{site with content := ["return","err"]},rfl⟩]
  else []

def rows (d : Dispatch) (pc : Nat) (site : Line) (cut : Grant) :=
  casesOf d pc site cut d.targets.zipIdx ++ returns d pc site

def Granted (p : Proc) (d : Dispatch) (c : Grant) := Protocol.Cut p.imports d.transfer.binding.grants c

theorem granted_iff : grantCut? p.imports d.transfer.binding.grants = .ok c ↔ Granted p d c := by
  apply Protocol.cut_iff
  cases d.transfer <;> unfold Dispatch.Transfer.binding <;> exact Protocol.binding_only (Call.parse_iff.mp rfl)

def Compatible (scope : ProcedureScope) (p original : Proc) (name : String) :=
  ∃ worker, scope.resolveCall p.layoutSite name = .ok worker ∧
    Methods.formals original [] = Methods.formals worker [] ∧ original.capabilities = worker.capabilities

def Ready (scope : ProcedureScope) (p : Proc) (d : Dispatch) (c : Grant) :=
  Granted p d c ∧ ∃ original, scope.resolveCall p.layoutSite d.first = .ok original ∧
    ∀ name ∈ d.targets, Compatible scope p original name

private def finish (d : Dispatch) (pc : Nat) (site : Line) (blocks : Array (Block site.location)) : Array (Block site.location) :=
  let (ok,no,_) := labels pc d.transfer
  if d.transfer.isTail then
    (blocks.push ⟨ok,{site with content := ["return","ok"]},rfl⟩).push ⟨no,{site with content := ["return","err"]},rfl⟩
  else blocks

private theorem finished (d pc site bs) : (finish d pc site bs).toList = bs.toList ++ returns d pc site := by
  simp only [finish,returns]
  split <;> simp

private def step (scope : ProcedureScope) (p original : Proc) (d : Dispatch) (pc : Nat) (site : Line)
    (pos : String × Nat) (blocks : Array (Block site.location)) : Result (ForInStep (Array (Block site.location))) := do
  let worker ← scope.resolveCall p.layoutSite pos.1
  unless Methods.sameFrame original [] worker do throw "dispatch targets must have the same input and output slot types"
  let cut ← grantCut? p.imports d.transfer.binding.grants
  return .yield ((blocks.push (test d pc site pos.2)).push (arm d pc site cut pos.1 pos.2))

private theorem program (found : Reads site.words d) :
    expand scope p pc site = (do
      let original ← scope.resolveCall p.layoutSite d.first
      let blocks ← forIn d.targets.zipIdx #[] (step scope p original d pc site)
      return finish d pc site blocks) := by
  rw [expand,parse_iff.mpr found]
  simp only [show (Except.ok (some d) : Result _) = pure (some d) from rfl,pure_bind,bind_pure]
  congr 1
  funext original
  congr 1
  funext blocks
  simp only [finish]; split <;> rfl

private theorem advance :
    step scope p original d pc site pos bs = .ok out ↔
      ∃ cut, Granted p d cut ∧ Compatible scope p original pos.1 ∧
        out = .yield ((bs.push (test d pc site pos.2)).push (arm d pc site cut pos.1 pos.2)) := by
  simp only [Compatible,←Packages.Resolution.frame_iff,←granted_iff]
  unfold step
  cases h : scope.resolveCall p.layoutSite pos.1 with
  | error _ => simp [h,bind,Except.bind]
  | ok worker =>
    cases eq : Methods.sameFrame original [] worker <;>
      cases g : grantCut? p.imports d.transfer.binding.grants <;>
      simp [bind,Except.bind,eq,pure,Except.pure,throw] <;> exact eq_comm

private theorem gather {site : Line} {bs out : Array (Block site.location)} (grant : Granted p d cut) :
    forIn (xs : List (String × Nat)) bs (step scope p original d pc site) = Except.ok out ↔
      (∀ x ∈ xs, Compatible scope p original x.1) ∧
        out.toList = bs.toList ++ casesOf d pc site cut xs := by
  induction xs generalizing bs with
  | nil => simp [casesOf,eq_comm,pure,Except.pure]
  | cons x xs ih =>
    rw [List.forIn_cons,bind_iff,List.forall_mem_cons]
    constructor
    · rintro ⟨tr,read,more⟩
      obtain ⟨c,g,a,rfl⟩ := advance.mp read
      obtain rfl := Except.ok.inj ((granted_iff.mpr g).symm.trans (granted_iff.mpr grant))
      obtain ⟨rest,done⟩ := ih.mp more
      exact ⟨⟨a,rest⟩,by simpa [casesOf] using done⟩
    · rintro ⟨⟨a,rest⟩,done⟩
      refine ⟨_,advance.mpr ⟨_,grant,a,rfl⟩,?_⟩
      exact ih.mpr ⟨rest,by simpa [casesOf] using done⟩

private theorem start {site : Line} {bs out : Array (Block site.location)} (h : forIn d.targets.zipIdx bs (step scope p original d pc site) = Except.ok out) :
    ∃ cut, Granted p d cut := by
  simp only [Dispatch.targets,List.zipIdx_cons,List.forIn_cons] at h
  obtain ⟨_,read,_⟩ := bind_iff.mp h
  obtain ⟨c,g,_⟩ := advance.mp read
  exact ⟨c,g⟩

private theorem numbered {P : α → Prop} {xs : List α} :
    (∀ x ∈ xs.zipIdx, P x.1) ↔ ∀ x ∈ xs, P x := by
  have project (ys : List (α × Nat)) : (∀ x ∈ ys, P x.1) ↔ ∀ x ∈ ys.map Prod.fst, P x := by simp
  rw [project,List.zipIdx_map_fst]

theorem expand_iff (found : Reads site.words d) :
    expand scope p pc site = .ok out ↔ ∃ cut, Ready scope p d cut ∧ out.toList = rows d pc site cut := by
  rw [program found,bind_iff]
  constructor
  · rintro ⟨original,first,run⟩
    obtain ⟨bs,walk,done⟩ := bind_iff.mp run
    cases done
    obtain ⟨c,grant⟩ := start walk
    obtain ⟨names,layout⟩ := (gather grant).mp walk
    exact ⟨c,⟨grant,_,first,numbered.mp names⟩,by simp [finished,layout,rows]⟩
  · rintro ⟨c,⟨grant,original,first,names⟩,layout⟩
    let bs := (casesOf d pc site c d.targets.zipIdx).toArray
    refine ⟨_,first,bind_iff.mpr ⟨bs,(gather grant).mpr ⟨numbered.mpr names,rfl⟩,?_⟩⟩
    apply congrArg Except.ok
    apply Array.toList_inj.mp
    simp [finished,layout,rows,bs]

theorem expanded_iff (h : Indexed site.words) :
    expand scope p pc site = .ok out ↔ ∃ d cut, Reads site.words d ∧ Ready scope p d cut ∧ out.toList = rows d pc site cut := by
  constructor
  · intro done
    have read := done
    unfold expand at read
    obtain ⟨d,parse,_⟩ := bind_iff.mp read
    cases d with
    | none => exact (none_iff.mp parse h).elim
    | some d =>
      have syntax_ := parse_iff.mp parse
      obtain ⟨c,ready,e⟩ := (expand_iff syntax_).mp done
      exact ⟨d,c,syntax_,ready,e⟩
  · rintro ⟨d,c,shape,compat,e⟩
    exact (expand_iff shape).mpr ⟨c,compat,e⟩

theorem skipped (h : ¬Indexed site.words) : expand scope p pc site = .ok #[] := by
  rw [expand,ordinary h]
  rfl

end ViveProofs.CoreSyntax.Dispatch
