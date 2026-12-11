-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Headers

/-! The table preserves each written binder and resolves fixed
    types in the declaration's lexical environment. No body
    evaluation or call-site inference enters the plan. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

def add (env : TypeEnv) (path : String) (m : Table) (d : Decl) : Table :=
  match described env path d with
  | some t => m.insert d.name.text t
  | none => m

def group (env : TypeEnv) (m : Table) (unit : Input) := unit.2.declarations.foldl (add env unit.1) m

def schemes (env : TypeEnv) (units : Array Input) := units.foldl (group env) {}

def LegalUnit (env : TypeEnv) (pub : Visible) (unit : Input) := ∀ d ∈ unit.2.declarations, Legal env pub d
def LegalGroup (units : Array Input) (env : TypeEnv) (pub : Visible) := ∀ unit ∈ units, LegalUnit env pub unit

private theorem register_iff (env pub path table d out) :
    Elaboration.Templates.register env pub path table d = .ok out ↔ Legal env pub d ∧ out = add env path table d := by
  simp only [Elaboration.Templates.register, bind_ok, header_iff, add]
  simp only [and_assoc, exists_and_left, exists_eq_left]
  cases described env path d <;> simp [pure, Except.pure, eq_comm]

private theorem fold_iff {act : β → α → Except String β} {add : β → α → β} {check : α → Prop}
    (step : ∀ s x t, act s x = .ok t ↔ check x ∧ t = add s x) (xs : Array α) (s t : β) :
    xs.foldlM act s = .ok t ↔ (∀ x ∈ xs, check x) ∧ t = xs.foldl add s := by
  have walk (ls : List α) (s : β) : ls.foldlM act s = .ok t ↔ (∀ x ∈ ls, check x) ∧ t = ls.foldl add s := by
    induction ls generalizing s with
    | nil => simp [pure, Except.pure, eq_comm]
    | cons x xs ih =>
      rw [List.foldlM_cons, bind_ok, List.foldl_cons, List.forall_mem_cons]
      simp [step, ih, and_assoc, exists_and_left]
  simpa [Array.foldlM_toList, Array.foldl_toList] using walk xs.toList s

theorem headers_iff (units : Array Input) (env : TypeEnv) (pub : Visible) (ts : Table) :
    Elaboration.Templates.headers units env pub = .ok ts ↔ LegalGroup units env pub ∧ ts = schemes env units := by
  unfold Elaboration.Templates.headers LegalGroup schemes
  apply fold_iff
  rintro table ⟨path, m⟩ out
  exact fold_iff (register_iff env pub path) m.declarations table out

theorem collect_headers (ok : Elaboration.Templates.collect units env pub = .ok ts) :
    LegalGroup units env pub ∧ ts = schemes env units := by
  unfold Elaboration.Templates.collect at ok
  obtain ⟨table, read, ok⟩ := bind_ok.mp ok
  repeat' first
    | (cases Except.ok.inj ok; exact (headers_iff ..).mp read)
    | obtain ⟨_, _, ok⟩ := bind_ok.mp ok

def Written (env : TypeEnv) (units : Array Input) (key : String) (t : NumericTemplate) :=
  ∃ u ∈ units, ∃ d ∈ u.2.declarations, d.name.text = key ∧ described env u.1 d = some t

private def Supplied (d : Decl) (key : String) :=
  d.name.text = key ∧ (candidate d).isSome = true

def Declared (units : Array Input) (key : String) :=
  ∃ u ∈ units, ∃ d ∈ u.2.declarations, Supplied d key

private theorem insert_mem (path) (m : Table) (d key) : key ∈ add env path m d ↔ key ∈ m ∨ Supplied d key := by
  cases val : candidate d <;> simp [add,described,val,Supplied,Std.HashMap.mem_insert,or_comm]

private theorem ever {op : β → α → β} {after : β → Prop} {source : α → Prop}
    (h : ∀ t x, after (op t x) ↔ after t ∨ source x) (xs : Array α) (m : β) :
    after (xs.foldl op m) ↔ after m ∨ ∃ x ∈ xs, source x := by
  have walk (ls : List α) (m : β) : after (ls.foldl op m) ↔ after m ∨ ∃ x ∈ ls, source x := by
    induction ls generalizing m with
    | nil => simp
    | cons x xs ih => simp [ih, h, or_assoc]
  simpa [Array.foldl_toList] using walk xs.toList m

theorem declared_iff (env : TypeEnv) (units : Array Input) (key : String) :
    key ∈ schemes env units ↔ Declared units key := by
  let fromUnit (u : Input) := ∃ d ∈ u.2.declarations, Supplied d key
  have unit (t : Table) (u : Input) : key ∈ group env t u ↔ key ∈ t ∨ fromUnit u :=
    ever (after := (key ∈ ·)) (fun t x => insert_mem u.1 t x key) _ _
  have all := ever (after := (key ∈ ·)) unit units {}
  simpa [schemes,Declared,fromUnit] using all

theorem source_of_scheme (hit : (schemes env units)[key]? = some t) : Written env units key t := by
  let prop (m : Table) := m[key]? = some t → Written env units key t
  suffices prop (schemes env units) from this hit
  unfold schemes
  rw [← Array.foldl_toList]
  apply List.foldlRecOn (motive := prop)
  · simp [prop]
  intro table prior u mem
  unfold group
  rw [← Array.foldl_toList]
  apply List.foldlRecOn (motive := prop)
  · exact prior
  intro m before d member read
  unfold add at read
  cases val : described env u.1 d <;> rw [val] at read
  · exact before read
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at read
  split at read
  · exact ⟨u, Array.mem_toList.mp mem, d, Array.mem_toList.mp member, by assumption, val.trans read⟩
  · exact before read

def Distinct (env : TypeEnv) (units : Array Input) := ∀ name t u, Written env units name t → Written env units name u → t = u

theorem lookup (distinct : Distinct env units) (key : String) (t : NumericTemplate) :
    (schemes env units)[key]? = some t ↔ Written env units key t := by
  refine ⟨source_of_scheme, fun h => ?_⟩
  have source : Declared units key := by
    obtain ⟨u,here,d,hit,n,plan⟩ := h
    exact ⟨u,here,d,hit,n,by simpa [described] using congrArg Option.isSome plan⟩
  have mem := (declared_iff env units key).mpr source
  have has : (schemes env units)[key]?.isSome := by simpa using mem
  obtain ⟨s, val⟩ := Option.isSome_iff_exists.mp has
  rw [val, distinct key s t (source_of_scheme val) h]

def Authored (units : Array Input) (env : TypeEnv) (pub : Visible) (key : String) (t : NumericTemplate) :=
  ∃ u ∈ units, ∃ d ∈ u.2.declarations, d.name.text = key ∧
    ∃ fn b, d.value = .function fn ∧ Valid env pub d fn b ∧ t = plan env u.1 d fn b

theorem collected (ok : Elaboration.Templates.collect units env pub = .ok ts) (hit : ts[key]? = some t) :
    Authored units env pub key t := by
  obtain ⟨legal, eq⟩ := collect_headers ok
  rw [eq] at hit
  obtain ⟨u, m, d, mem, name, found⟩ := source_of_scheme hit
  obtain ⟨⟨fn,b⟩, pick, same⟩ := Option.map_eq_some.mp found
  exact ⟨u, m, d, mem, name, fn, b, ((candidate_iff ..).mp pick).1, legal _ m _ mem _ _ pick, same.symm⟩

end ViveProofs.Inference.Templates
