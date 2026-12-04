-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Clone

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

private theorem excluded (p : Checked) :
    (((graph p).procs.filter (·.excludesExplicitFault)).map (·.decl.name)) = ((p.procs.filter (·.excludesExplicitFault)).map (·.decl.name)) := by
  simp [graph,List.filter_map,worker,procedure,List.map_map,Function.comp_def]

private theorem mapM_rows (xs : List α) (pick_ : α → Result β) (f : β → γ) :
    xs.mapM (fun x => (pick_ x).map f) = (xs.mapM pick_).map (List.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons,ih]
    cases pick_ x <;> cases xs.mapM pick_ <;> rfl

private theorem clones (tokens : Headers p) (named : List (ProcInstance × String)) (mode : ImageLayout) :
    (named.mapM fun (inst,symbol) => clone (graph p) named spare inst symbol key (mode.clock (graph p) named)) =
      (named.mapM fun (inst,symbol) => clone p named spare inst symbol key (mode.clock p named)).map (List.map template) := by
  rw [←mapM_rows]
  apply congrArg (fun read => named.mapM read)
  funext pair
  obtain ⟨inst,symbol⟩ := pair
  rw [clock]
  exact cloned tokens inst

private def data (i : ConcreteImage) := (i.recheck,i.named,i.keyName,i.privateNames)

private theorem name (d : Proc) : (template d).name = d.name := by unfold template; split <;> first | rfl | split <;> rfl
private theorem leaf (d : Proc) : (template d).nativeLeaf = d.nativeLeaf := by unfold template; split <;> first | rfl | split <;> rfl
private theorem private_ (d : Proc) : (template d).isPrivate = d.isPrivate := by unfold template; split <;> first | rfl | split <;> rfl
private theorem again (d : Proc) : template (template d) = template d := by
  unfold template
  by_cases h : d.nativeLeaf.isSome <;> by_cases m : d.byteMap.isSome && !d.floatFamily <;>
    simp [h,m,procedure,Array.map_map,Function.comp_def,text_stable]
private theorem published (a : Proc) : template {a with isPrivate := false} = {template a with isPrivate := false} := by
  unfold template
  split <;> first | rfl | split <;> rfl

private theorem installed (a : Proc) (mark : Bool) :
    template (if mark then {template a with isPrivate := false} else template a) =
      template (if mark then {a with isPrivate := false} else a) := by
  cases mark <;> simp only [Bool.false_eq_true,↓reduceIte,published,again]

private theorem after (f : α → β) : (pure x : Result α).map f = .ok (f x) := rfl

theorem expanded (d : Proc) : Admission.expandInput true (template d) = Admission.expandInput true d := by
  unfold template
  split
  · rfl
  split
  · rename_i yes
    have flags := Bool.and_eq_true_iff.mp yes
    cases h : d.byteMap
    · simp [h] at flags
    · have no : d.floatFamily = false := by simpa using flags.2
      simp [Admission.expandInput,procedure,h,no]
  · rfl

private theorem inputs (ds : List Proc) :
    (ds.map template).mapM (Admission.expandInput true) = ds.mapM (Admission.expandInput true) := by
  induction ds <;> simp_all [expanded]

private theorem prepared (i : ConcreteImage) : i.recheck = Admission.checkBindings
    {i.program with procs := i.program.procs.map template} true (fun unit _ _ => unit.checked)
    (excludedFaults := i.excludedFaults) := by
  simp only [ConcreteImage.recheck,Admission.checkBindings,Admission.prepareBindings,Admission.bindBodies,inputs]

private theorem rebuilt (tokens : Headers p) (all : List ProcInstance) :
    (ConcreteImage.build (graph p) entry all req imageLayout).map data = (ConcreteImage.build p entry all req imageLayout).map data := by
  simp only [ConcreteImage.build,clones tokens,types,excluded,then_map,map_then,after,data,prepared,
    List.foldl_map,List.map_map,Function.comp_def,List.map_append,installed]
  unfold markPrivate
  simp only [name,private_,leaf]

private theorem permitted (a b : Result ConcreteImage) (order : a.map data = b.map data)
    (k : ConcreteImage → Result β) (same : ∀ x y, data x = data y → k x = k y) : (a >>= k) = (b >>= k) := by
  cases a <;> cases b <;> try contradiction
  · cases order; rfl
  · exact same _ _ (Except.ok.inj order)

/-- Reconstruction supplies the same concrete program to the checker.
    It receives equal key requests, private names and resident edits. -/
theorem generated (tokens : Headers p) (all : List ProcInstance) :
    lowerInstances (graph p) entry all false rest imageLayout = lowerInstances p entry all false rest imageLayout := by
  simp only [lowerInstances,needed,method,Bool.false_and,Bool.false_eq_true,↓reduceIte,pure_bind]
  congr 1
  funext req
  apply permitted _ _ (rebuilt tokens all)
  intro x y equal
  simp only [data,Prod.mk.injEq] at equal
  obtain ⟨checked,named,keys,priv⟩ := equal
  simp only [ConcreteImage.prune,checked,named,keys,priv]

theorem lower (tokens : Headers p) (entry : String) : lowerKeys (graph p) entry = lowerKeys p entry := by
  simp only [lowerKeys,concrete,generated tokens]

end ViveProofs.Packages.Codec.Select
