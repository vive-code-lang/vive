-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.ByteInputs.Forwarding

namespace Vive.Core.ByteInputs

open FormalPlan (Edge Rules Summaries accepted prune index_lookup)

def input (s : Slot) :=
  s.live && s.origins.isNone && s.ty.isLoanDescriptor

def inputAt (proc : CheckedProc) (s : Slot) (i : Nat) :=
  input s && (match proc.decl.nativeLeaf with
    | some (.linked w) => w.retained.contains i
    | some (.region "edit" "-") => false
    | _ => true)

def rules (proc : CheckedProc) : Rules :=
  let inputs := Analysis.Indexed.filterMap proc.decl.args fun i s => if inputAt proc s i then some i else none
  if inputs.isEmpty then [] else collectInputs inputs proc.code

def prepare (p : Checked) : Summaries := p.procs.map fun proc => (proc.decl.name,rules proc)

abbrev Index := FormalPlan.Index
abbrev index := FormalPlan.index

def build (p : Checked) : Plan := FormalPlan.solve (prepare p)

private theorem closed (p : Checked) : build p = [] ∨ prune (prepare p) (build p) = build p :=
  FormalPlan.closed (prepare p)

private theorem lookup_procs (procs : List CheckedProc) (row : CheckedProc → List Nat) (name : String) :
    ((procs.map fun proc => (proc.decl.name,row proc)).lookup name) =
      (procs.find? (·.decl.name == name)).map row := by
  induction procs with
  | nil => rfl
  | cons a rest ih =>
    by_cases eq : a.decl.name = name
    · simp [List.lookup,List.find?,eq]
    · have left : (name == a.decl.name) = false := by simpa using Ne.symm eq
      have right : (a.decl.name == name) = false := by simpa using eq
      simp [List.lookup,List.find?,left,right,ih]

private theorem step_kept (localOk : localKeeps i line = true)
    (calls : ∀ d ∈ edges i line, contains plan d.1 d.2 = true) : retains plan i line = true := by
  cases line with
  | step op yes no =>
    cases op <;> first | exact localOk | skip
    case call name types args windows =>
      apply List.all_eq_true.mpr
      intro pair member
      rcases pair with ⟨a,j⟩
      by_cases same : a = i
      · subst a
        have edge : (name,j) ∈ edges i (.step (.call name types args windows) yes no) :=
          List.mem_filterMap.mpr ⟨(i,j),member,by simp⟩
        simpa using calls (name,j) edge
      · simp [same]
  | jump _ | ret _ | fault => exact localOk

private theorem collect_kept {plan : Plan} {i : Nat} (lines : List Instr) {acc result : List Edge}
    (done : collect i lines acc = some result) (valid : ∀ d ∈ result, contains plan d.1 d.2 = true) :
    (∀ line ∈ lines, retains plan i line = true) ∧ ∀ d ∈ acc, contains plan d.1 d.2 = true := by
  induction lines generalizing acc with
  | nil => simp [collect] at done; subst result; exact ⟨by simp,valid⟩
  | cons line rest ih =>
    simp only [collect] at done
    split at done
    next localOk =>
      obtain ⟨tail,all⟩ := ih done
      exact ⟨List.forall_mem_cons.mpr ⟨step_kept localOk (fun d h => all d (List.mem_append_left _ h)),tail⟩,
        fun d h => all d (List.mem_append_right _ h)⟩
    next => contradiction

private theorem rules_kept {proc : CheckedProc} {i : Nat} (selected : i ∈ accepted (contains plan) (rules proc)) :
    proc.code.all (retains plan i) = true := by
  obtain ⟨⟨j,deps⟩,member,eq⟩ := List.mem_map.mp selected
  change j = i at eq; subst j
  obtain ⟨rule,ok⟩ := List.mem_filter.mp member
  unfold rules at rule
  dsimp only at rule
  split at rule
  · contradiction
  · obtain ⟨k,_,picked⟩ := List.mem_filterMap.mp rule
    cases h : collect k proc.code.toList [] with
    | none => simp [h] at picked
    | some deps' =>
      simp [h] at picked
      obtain ⟨rfl,rfl⟩ := picked
      have checked := (collect_kept proc.code.toList h (List.all_eq_true.mp ok)).1
      rw [← Array.all_toList]
      exact List.all_eq_true.mpr checked

theorem validated (p : Checked) : ∀ {name j proc}, contains (build p) name j = true →
    p.procs.find? (·.decl.name == name) = some proc → proc.code.all (retains (build p) j) = true := by
  intro name j proc admitted found
  rcases closed p with empty | fixed
  · simp [contains,empty,List.lookup] at admitted
  · have checked : contains (prune (prepare p) (build p)) name j = true := by rwa [fixed]
    apply rules_kept
    change j ∈ accepted (fun k i => ((build p).lookup k).any (·.contains i)) (rules proc)
    simpa [contains,prune,prepare,List.map_map,Function.comp_def,index_lookup,lookup_procs,found,
      List.contains_iff_mem] using checked

/-- A word occupies no position in the retained descriptor plan. -/
theorem excludes_word {p : Checked} (found : p.procs.find? (·.decl.name == name) = some proc)
    (arg : proc.decl.args[i]? = some slot) (word : slot.ty = .word) :
    i ∉ (index (build p)).getD name [] := by
  intro hit
  rcases closed p with empty | fixed
  · simp [empty, index, FormalPlan.index] at hit
  rw [Std.HashMap.getD_eq_getD_getElem?, FormalPlan.index_lookup, ← fixed] at hit
  simp only [prune, prepare, List.map_map, Function.comp_def, lookup_procs, found,
    Option.map_some, Option.getD_some] at hit
  simp [accepted, rules, List.mem_filterMap, Prod.exists, List.mk_mem_zipIdx_iff_getElem?,
    arg, inputAt, input, word, Ty.isLoanDescriptor, Ty.isByteView] at hit

end Vive.Core.ByteInputs
