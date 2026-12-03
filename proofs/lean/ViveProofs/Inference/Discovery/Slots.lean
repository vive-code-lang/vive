-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Views

/-! A resource type discovered by an ordinary call can be installed
    on an omitted private view at its original formal position. The
    declaration and prepared signature are paired in parameter order. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Ownership.Signatures Traversal

abbrev Prepared := Token × Var × ParamMode
abbrev Slots := Std.HashSet Var

def OmittedView (fn : FunctionDecl) (sig : Signature) (i : Var) :=
  ∃ pair ∈ fn.params.toList.zip sig.params.toList,
    pair.1.type = none ∧ pair.2.2.2 = .view ∧ pair.2.2.1 = i

def DeclaresView (q : Problem) (d : Decl) (i : Var) :=
  ∃ fn sig, d.value = .function fn ∧ ViewHeader d fn ∧ q.signatures[d.name.text]? = some sig ∧ OmittedView fn sig i

def ViewInput (q : Problem) (ds : Array Decl) (i : Var) := ∃ d ∈ ds, DeclaresView q d i

private def add (slots : Slots) (p : ParamDecl) (arg : Prepared) :=
  if p.type.isNone && arg.2.2 == .view then slots.insert arg.2.1 else slots

private def fromHeader (slots : Slots) (fn : FunctionDecl) (sig : Signature) : Slots := Id.run do
  let mut slots := slots
  for p in fn.params, (_,v,mode) in sig.params do
    if p.type.isNone && mode == .view then slots := slots.insert v
  return slots

private theorem fromHeader_fold (slots : Slots) (fn : FunctionDecl) (sig : Signature) :
    fromHeader slots fn sig = foldPairs add slots fn.params sig.params := by
  unfold fromHeader foldPairs
  dsimp only
  congr 3
  funext p st
  cases h : Stream.next? st.1 with
  | none => rfl
  | some pair =>
    rcases pair with ⟨⟨_,_,_⟩, rest⟩
    unfold add
    dsimp only
    split <;> rfl

private def collect (q : Problem) (slots : Slots) (d : Decl) :=
  match d.value with
  | .function fn =>
    if privateViewInference d fn then
      match q.signatures[d.name.text]? with
      | some sig => fromHeader slots fn sig
      | none => slots
    else slots
  | _ => slots

private theorem slots_fold (q : Problem) (ds : Array Decl) : resourceSlots q ds = ds.toList.foldl (collect q) {} := by
  have eq : resourceSlots q ds =
      (forIn ds ({} : Slots) (fun d st => pure (.yield (collect q st d))) : Id Slots).run := by
    unfold resourceSlots
    simp only [bind_pure]
    congr 2
    funext d st
    unfold collect
    cases d.value <;> try rfl
    rename_i fn
    dsimp only
    cases privateViewInference d fn
    · rfl
    · cases q.signatures[d.name.text]? <;> rfl
  rw [eq, ← Array.forIn_toList]
  simp [Id.run]

private theorem members (act : Slots → α → Slots) (p : α → Prop) (items : List α) (start : Slots)
    (law : ∀ s x, i ∈ act s x ↔ i ∈ s ∨ p x) :
    i ∈ items.foldl act start ↔ i ∈ start ∨ ∃ x ∈ items, p x := by
  induction items generalizing start with
  | nil => simp
  | cons x xs ih => simp [ih, law, or_assoc]

private theorem view_mode (mode : ParamMode) : (mode == .view) = true ↔ mode = .view := by
  cases mode <;> constructor <;> intro h <;> cases h <;> rfl

private theorem fromHeader_iff (slots : Slots) (fn : FunctionDecl) (sig : Signature) (i : Var) :
    i ∈ fromHeader slots fn sig ↔ i ∈ slots ∨ OmittedView fn sig i := by
  rw [fromHeader_fold, foldPairs_eq]
  unfold OmittedView
  apply members
  rintro s ⟨p, a⟩
  have test : (p.type.isNone && a.2.2 == .view) = true ↔ p.type = none ∧ a.2.2 = .view := by
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none, view_mode]
  unfold add
  by_cases ok : p.type = none ∧ a.2.2 = .view
  · rw [if_pos (test.mpr ok)]
    simp [Std.HashSet.mem_insert, ok, or_comm]
  · rw [if_neg (fun h => ok (test.mp h))]
    simp [← and_assoc, ok]

private theorem collect_iff (q : Problem) (slots : Slots) (d : Decl) (i : Var) :
    i ∈ collect q slots d ↔ i ∈ slots ∨ DeclaresView q d i := by
  unfold collect DeclaresView
  cases d.value <;> simp
  rename_i fn
  rw [← private_header]
  split
  · cases q.signatures[d.name.text]? <;> simp_all [fromHeader_iff]
  · simp_all

theorem resource_slots (q : Problem) (ds : Array Decl) (i : Var) :
    i ∈ resourceSlots q ds ↔ ViewInput q ds i := by
  rw [slots_fold, members _ (fun d => DeclaresView q d i) _ _ (fun s d => collect_iff q s d i)]
  simp [ViewInput]

def Copyable (env : TypeEnv) (t : Ty) :=
  Ownership.coreType? env t = none ∧ env.hasResident t = false ∧
    (env.isRecord t = true ∨ env.isOutcome t = true ∨ env.isScalar t = true)

def Permits (q : Problem) (ds : Array Decl) (i : Var) (t : Ty) :=
  Copyable q.env t ∨ (ViewInput q ds i ∧ Retained q.env t)

theorem eligible_iff (q : Problem) (ds : Array Decl) (i : Var) (t : Ty) :
    eligible q.env (resourceSlots q ds) i t = true ↔ Permits q ds i t := by
  simp only [eligible, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    ← Std.HashSet.mem_iff_contains, resource_slots, inferred_resource, Permits, Copyable, and_assoc, or_assoc]

end ViveProofs.Inference.Discovery
