-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Program

/-! Specialization preserves the index, path, declaration and
    occurrence count of each ordinary name. Every additional
    position has a name in the reserved instance namespace. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open Persistence (Original)
open ViveProofs.Effects.Generation (input output check_prepared)

theorem Published.new_name (h : Published env base ts log ns fs) (at_ : fs[i]? = some f) (lo : base ≤ i) :
    ∃ name j, generated name j = f.decl.name.text := by
  obtain ⟨k, n, hit, _, w⟩ := h.position lo at_
  obtain ⟨j, _, eq⟩ := h.numbered.source _ _ hit
  exact ⟨k.1,j,eq.trans w.name.symm⟩

theorem Published.original (h : Published env base ts log ns fs) (at_ : fs[i]? = some f)
    (orig : Original f.decl.name.text) : i < base := by
  by_cases b : i < base
  · exact b
  obtain ⟨name,j,eq⟩ := h.new_name at_ (by omega)
  exact (orig _ _ eq).elim

private theorem before {ws : Array Work} {fs : Array CheckedFunction}
    (h : ws.toList.map input <+: fs.toList.map output) (b : i < ws.size) :
    ws[i]?.map input = fs[i]?.map output := by
  obtain ⟨xs,eq⟩ := h
  have pos := congrArg (fun ls : List (String × Decl) => ls[i]?) eq
  simpa [List.getElem?_append,b] using pos

theorem checkPrepared_original {i : Nat} (ok : checkPrepared units env ext pub = .ok out)
    (at_ : out.functions[i]? = some f) (orig : Original f.decl.name.text) :
    ∃ w, (workList units)[i]? = some w ∧ f.path = w.path ∧ f.decl = w.decl := by
  obtain ⟨_,_,_,_,_,_,report⟩ := checkPrepared_instances ok
  have bound := report.published.original at_ orig
  have same := before (check_prepared ok).1.order bound
  simp only [at_, Option.map_some] at same
  obtain ⟨w,slot,ident⟩ := Option.map_eq_some.mp same
  exact ⟨w,slot,Prod.mk.inj ident.symm⟩

theorem checkPrepared_authored {i : Nat} (ok : checkPrepared units env ext pub = .ok out)
    (at_ : (workList units)[i]? = some w) :
    ∃ f, out.functions[i]? = some f ∧ f.path = w.path ∧ f.decl = w.decl := by
  have same := before (check_prepared ok).1.order (Array.getElem?_eq_some_iff.mp at_).1
  simp only [at_, Option.map_some] at same
  obtain ⟨f,slot,ident⟩ := Option.map_eq_some.mp same.symm
  exact ⟨f,slot,Prod.mk.inj ident⟩

theorem checkPrepared_name (ok : checkPrepared units env ext pub = .ok out)
    (orig : Original n) (i : Nat) :
    out.functions[i]?.map (·.decl.name.text) = some n ↔ (workList units)[i]?.map (·.decl.name.text) = some n := by
  constructor
  · intro h
    obtain ⟨f,hit,rfl⟩ := Option.map_eq_some.mp h
    obtain ⟨w,place,_,eq⟩ := checkPrepared_original ok hit orig
    simp [place,eq]
  · intro h
    obtain ⟨w,hit,rfl⟩ := Option.map_eq_some.mp h
    obtain ⟨f,place,_,eq⟩ := checkPrepared_authored ok hit
    simp [place,eq]

theorem checkPrepared_projection (ok : checkPrepared units env ext pub = .ok out) (orig : Original n) :
    (out.functions.toList.filter (·.decl.name.text == n)).map output =
      ((workList units).toList.filter (·.decl.name.text == n)).map input := by
  obtain ⟨extra,eq⟩ := (check_prepared ok).1.order
  let want (x : String × Decl) := x.2.name.text == n
  have absent : extra.filter want = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro loc mem yes
    obtain ⟨i,b,rfl⟩ := List.getElem_of_mem mem
    let j := (workList units).size + i
    have found : out.functions[j]?.map output = some extra[i] := by
      have val := congrArg (fun ls : List (String × Decl) => ls[j]?) eq
      have sub : (workList units).size + i - (workList units).size = i := by omega
      simpa [List.getElem?_append,j,b,sub] using val.symm
    obtain ⟨f, at_, hit⟩ := Option.map_eq_some.mp found
    have name : f.decl.name.text = n := by rw [← hit] at yes; exact beq_iff_eq.mp yes
    obtain ⟨w,slot,_⟩ := checkPrepared_original ok at_ (name.symm ▸ orig)
    have := (Array.getElem?_eq_some_iff.mp slot).1
    omega
  have both := congrArg (List.filter want) eq
  simpa [List.filter_map, absent, want, input, output, Function.comp_def] using both.symm

theorem checkPrepared_count (ok : checkPrepared units env ext pub = .ok out) (orig : Original n) :
    out.functions.toList.countP (·.decl.name.text == n) = (workList units).toList.countP (·.decl.name.text == n) := by
  simpa [List.countP_eq_length_filter] using congrArg List.length (checkPrepared_projection ok orig)

theorem checkPrepared_distinct (ok : checkPrepared units env ext pub = .ok out)
    (authored : ∀ w ∈ workList units, Original w.decl.name.text)
    (unique : ((workList units).toList.map (·.decl.name.text)).Nodup) :
    (out.functions.toList.map (·.decl.name.text)).Nodup := by
  obtain ⟨_,_,_,_,_,_,report⟩ := checkPrepared_instances ok
  let ws := workList units
  let fs := out.functions
  have named (i : Nat) (a : i < ws.size) (b : i < fs.size) : fs[i].decl.name.text = ws[i].decl.name.text := by
    have eq := before (check_prepared ok).1.order a
    change ws[i]?.map input = fs[i]?.map output at eq
    rw [Array.getElem?_eq_getElem a, Array.getElem?_eq_getElem b] at eq
    have val : input ws[i] = output fs[i] := Option.some.inj eq
    exact congrArg (fun p : String × Decl => p.2.name.text) val.symm
  apply List.pairwise_iff_getElem.mpr
  intro i j a b lt same
  have l : i < fs.size := by simpa using a
  have r : j < fs.size := by simpa using b
  have eq : fs[i].decl.name.text = fs[j].decl.name.text := by simpa using same
  by_cases x : i < ws.size
  · have orig := authored _ (Array.getElem_mem x)
    rw [← named i x l, eq] at orig
    have y : j < ws.size := report.published.original (Array.getElem?_eq_getElem r) orig
    rw [named i x l, named j y r] at eq
    have ne := List.pairwise_iff_getElem.mp unique i j (by simpa using x) (by simpa using y) lt
    exact ne (by simpa using eq)
  · have lo : ws.size ≤ i := Nat.le_of_not_gt x
    have hi : ws.size ≤ j := by omega
    have id := report.published.unique lo hi (Array.getElem?_eq_getElem l) (Array.getElem?_eq_getElem r) eq
    omega

end ViveProofs.Inference.Templates
