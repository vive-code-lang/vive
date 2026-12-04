-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Ports.Canonical

/-! The public signature through expansion of private inputs, staged results and byte maps. -/
namespace Vive.Core.KeyLower.Ports
open Result

structure Entry (d : Proc) : Prop where
  params : d.params = []
  published : d.isPrivate = false
  leaf : d.nativeLeaf = none
  plain : (ExclusiveSlices.children d).isEmpty

structure PublicAt (name : String) (want : List Port) (d : Proc) : Prop where
  eq : d.name = name
  params : d.params = []
  published : d.isPrivate = false
  leaf : d.nativeLeaf = none
  plain : (ExclusiveSlices.children d).isEmpty
  shape : DistinctPorts d → ports d = want

def WillPublish (name : String) (want : List Port) (mode : Bool) (d : Proc) :=
  ∀ e, Admission.expandInput mode d = .ok e → PublicAt name want e

def argumentTypes (d : Proc) := d.args.map (fun s => s.ty)

theorem same_first {a b : Proc} (eq : argumentTypes a = argumentTypes b) :
    (ExclusiveSlices.children a).isEmpty = (ExclusiveSlices.children b).isEmpty := by
  unfold ExclusiveSlices.children
  unfold argumentTypes at eq
  cases h : a.args <;> cases k : b.args <;> simp [h,k] at eq
  · rfl
  · obtain ⟨same,_⟩ := eq
    simp only [List.takeWhile,same]
    split <;> rfl

private theorem stages (h : StagedResults.expand d = .ok r) (ok : PublicAt name want d) :
    PublicAt name want r ∧ r.valueInputs = d.valueInputs := by
  simp only [StagedResults.expand,pure_bind] at h
  repeat' first | split at h | contradiction | obtain ⟨_,_,h⟩ := bind_ok h
  all_goals cases h
  all_goals refine ⟨⟨ok.eq,ok.params,ok.published,ok.leaf,?_,ok.shape⟩,rfl⟩
  all_goals first | exact ok.plain | rw [same_first (b := d) (by simp [argumentTypes,List.map_map,Function.comp_def])]; exact ok.plain

private theorem inputs (h : ValueInputs.expand d = .ok r) (ok : PublicAt name want d) : PublicAt name want r := by
  unfold ValueInputs.expand at h
  obtain ⟨_,made,h⟩ := bind_ok h
  obtain ⟨valid,_⟩ := stages made ok
  simp only [pure_bind] at h
  split at h
  · cases h; exact valid
  split at h <;> try contradiction
  split at h <;> try contradiction
  have ports_ := copied_ports h
  obtain ⟨_,_,h⟩ := bind_ok h
  cases h
  exact ⟨valid.eq,valid.params,valid.published,valid.leaf,valid.plain,fun unique => (ports_ unique).trans (valid.shape unique)⟩

private theorem map_public (spec : MapSpec) (name origin loc source : String) :
    PublicAt name (mapPorts spec) { (spec.elaborate name origin loc false) with sourceName := source } := by
  have eq := map_ports spec name origin loc false true
  refine ⟨?_,?_,?_,?_,?_,fun _ => eq⟩
  all_goals cases hp : spec.inPlace <;> simp only [MapSpec.elaborate,MapSpec.procedure,Id.run,hp,Bool.false_eq_true,↓reduceIte]
  all_goals rfl

private theorem recheck_inputs (h : ValueInputs.recheck d = .ok r) (ok : PublicAt name want d) : PublicAt name want r := by
  unfold ValueInputs.recheck at h
  split at h <;> first | exact (stages h ok).1 | exact inputs h ok

private def initial (mode : Bool) (d : Proc) := if mode then d else {d with
  childWindows := [], stagedResults := []
  args := d.args.map fun s => {s with placeHome := none}
  locals := d.locals.map fun s => {s with placeHome := none}}

private theorem Entry.seed (h : Entry d) (mode : Bool) :
    PublicAt d.name (ports (initial mode d)) (initial mode d) := by
  have same : argumentTypes (initial mode d) = argumentTypes d := by
    cases mode <;> simp [initial,argumentTypes,List.map_map,Function.comp_def]
  have plain := (same_first same).trans h.plain
  cases mode <;> exact ⟨rfl,h.params,h.published,h.leaf,plain,fun _=>rfl⟩

private theorem initial_ports (mode : Bool) (d : Proc) : declaredPorts (initial mode d) = declaredPorts d := by
  cases mode <;> simp only [initial,Bool.false_eq_true,↓reduceIte,declaredPorts,ports,List.map_map,Function.comp_def]; rfl

theorem Entry.publish (ok : Entry d) (mode : Bool) : WillPublish d.name (declaredPorts d) mode d := by
  let pub := initial mode d
  have original := ok.seed mode
  change PublicAt d.name (ports pub) pub at original
  rw [←initial_ports mode d]
  intro t made
  change PublicAt d.name (declaredPorts pub) t
  change (match pub.byteMap with
    | some spec => if pub.floatFamily then pure pub else pure { (spec.elaborate pub.name pub.origin pub.location pub.isPrivate) with sourceName := pub.sourceName }
    | none => Check.atSource pub.location (if mode then ValueInputs.recheck pub else ValueInputs.expand pub)) = Except.ok t at made
  cases repr : pub.byteMap <;> simp only [repr] at made
  · simp only [declaredPorts,repr,Option.elim_none,ite_self]
    split at made <;> first | exact recheck_inputs (of_mapError made) original | exact inputs (of_mapError made) original
  rename_i spec
  split at made
  · rename_i flag
    cases made
    simpa [declaredPorts,flag] using original
  rename_i flag
  cases made
  simp only [declaredPorts,repr,flag,Bool.false_eq_true,↓reduceIte,Option.elim_some]
  rw [←original.eq,original.published]
  exact map_public spec _ _ _ _

end Vive.Core.KeyLower.Ports
