-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Slots
import ViveProofs.Inference.Discovery.Views

/-! A numeric declaration is accepted as a template header exactly
    when it has one binder, no authored effects, a statement body,
    explicit value inputs and a permitted result. Its plan is the
    sequence of authored binder or fixed positions in order. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Surface.Rewrite (bind_ok pure_ok mapM_ok)

abbrev Visible := Std.HashSet String
abbrev Table := Std.HashMap String NumericTemplate
abbrev Input := String × ParsedModule

def candidate (d : Decl) : Option (FunctionDecl × Token) := do
  let .function fn := d.value | none
  let b ← fn.typeParameters[0]?
  return (fn, b)

def plan (env : TypeEnv) (path : String) (d : Decl) (fn : FunctionDecl) (binder : Token) : NumericTemplate :=
  { path, decl := d, binder, arity := fn.params.size
    parameterTypes := fn.params.map fun p => slot env binder.text p.type
    resultType := slot env binder.text fn.result }

def described (env : TypeEnv) (path : String) (d : Decl) := (candidate d).map fun p => plan env path d p.1 p.2

def Form (fn : FunctionDecl) (binder : Token) :=
  fn.typeParameters = #[binder] ∧ fn.effects = none ∧ ∃ body, fn.body = .statements body

def Positions (env : TypeEnv) (pub : Visible) (d : Decl) (fn : FunctionDecl) (b : Token) :=
  Allowed (Intrinsic env) b.text fn.result ∧
    ∀ p ∈ fn.params, p.mode = .value ∧ Allowed (Fixed env pub (pub.contains d.name.text)) b.text p.type

def Valid (env : TypeEnv) (pub : Visible) (d : Decl) (fn : FunctionDecl) (b : Token) :=
  Form fn b ∧ Positions env pub d fn b

def Legal (env : TypeEnv) (pub : Visible) (d : Decl) :=
  ∀ fn b, candidate d = some (fn, b) → Valid env pub d fn b

theorem candidate_iff (d : Decl) (fn : FunctionDecl) (b : Token) :
    candidate d = some (fn, b) ↔ d.value = .function fn ∧ fn.typeParameters[0]? = some b := by
  unfold candidate
  cases d.value <;> simp [Option.bind_eq_some]
  constructor
  · rintro ⟨hit, rfl⟩
    exact ⟨rfl, hit⟩
  · rintro ⟨rfl, hit⟩
    exact ⟨hit, rfl⟩

private def Written (p : ParamDecl) := p.mode = .value ∧ p.type.isSome = true

private theorem inputs (fn : FunctionDecl) :
    fn.params.all (fun p => p.mode == .value && p.type.isSome) = true ↔ ∀ p ∈ fn.params, Written p := by
  simp only [Array.all_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h p mem
    obtain ⟨i, b, rfl⟩ := Array.getElem_of_mem mem
    exact h i b
  · exact fun h i b => h _ (Array.getElem_mem b)

open Elaboration.Templates (headerForm)

private theorem shape_iff (found : fn.typeParameters[0]? = some b) :
    headerForm fn = true ↔ Form fn b ∧ (∃ n, fn.result = some (.named n)) ∧ ∀ p ∈ fn.params, Written p := by
  have param : fn.typeParameters.size = 1 ↔ fn.typeParameters = #[b] := by
    constructor
    · intro one
      obtain ⟨a, hit⟩ := Array.size_eq_one_iff.mp one
      have eq : a = b := by simpa [hit] using found
      rw [hit, eq]
    · intro eq
      simp [eq]
  have ret : (fn.result matches some (.named _)) = true ↔ ∃ n, fn.result = some (.named n) := by
    cases fn.result with
    | none => simp
    | some n => cases n <;> simp
  have body : (fn.body matches .statements _) = true ↔ ∃ xs, fn.body = .statements xs := by cases fn.body <;> simp
  simp only [headerForm, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, param, inputs, Form, and_assoc]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,body.mp d,ret.mp c,e⟩, fun ⟨a,b,d,c,e⟩ => ⟨a,b,ret.mpr c,body.mpr d,e⟩⟩

private theorem Valid.shape (h : Valid env pub d fn b) (found : fn.typeParameters[0]? = some b) : headerForm fn :=
  let ⟨n, named, _⟩ := h.2.1
  (shape_iff found).mpr ⟨h.1, ⟨n, named⟩, fun p m => ⟨(h.2.2 p m).1, (h.2.2 p m).2.explicit⟩⟩

private theorem mapped {xs : Array α} {f : α → Except String β} {g : α → β} {ok : α → Prop}
    (h : ∀ x ∈ xs, ∀ y, f x = .ok y ↔ ok x ∧ y = g x) (ys : Array β) :
    xs.mapM f = .ok ys ↔ (∀ x ∈ xs, ok x) ∧ ys = xs.map g := by
  rw [mapM_ok]
  constructor
  · rintro ⟨size, each⟩
    have bound (i : Nat) (b : i < xs.size) := size ▸ b
    have pos (i : Nat) (b : i < xs.size) := (h xs[i] (Array.getElem_mem b) _).mp (each i b (bound i b))
    refine ⟨?_, Array.ext (by simp [size]) ?_⟩
    · intro x hit
      obtain ⟨i, b, rfl⟩ := Array.getElem_of_mem hit
      exact (pos i b).1
    · intro i a b
      rw [Array.getElem_map]
      exact (pos i (by simpa using b)).2
  · rintro ⟨valid, rfl⟩
    refine ⟨by simp, ?_⟩
    intro i b _
    rw [Array.getElem_map]
    exact (h xs[i] (Array.getElem_mem b) _).mpr ⟨valid _ (Array.getElem_mem b), rfl⟩

private theorem chosen (ready : candidate d = some (fn,b)) (out : Option NumericTemplate) :
    Elaboration.Templates.header env pub path d = .ok out ↔ Valid env pub d fn b ∧ out = some (plan env path d fn b) := by
  obtain ⟨defn, first⟩ := (candidate_iff ..).mp ready
  simp only [Elaboration.Templates.header, defn, first]
  by_cases yes : headerForm fn = true
  · obtain ⟨form, _, written⟩ := (shape_iff first).mp yes
    let fixedInput := Fixed env pub (pub.contains d.name.text)
    have all (xs : Array (Option Ty)) :
        fn.params.mapM (Elaboration.Templates.inputType env path b pub (pub.contains d.name.text)) = .ok xs ↔
          (∀ p ∈ fn.params, p.mode = .value ∧ Allowed fixedInput b.text p.type) ∧
            xs = fn.params.map (fun p => slot env b.text p.type) := by
      apply mapped
      intro p mem ty
      obtain ⟨mode, named⟩ := written p mem
      rw [input_iff _ _ _ _ _ _ named, Position]
      simp [mode, fixedInput]
    simp only [yes, ↓reduceIte, pure_bind, bind_ok, result_iff, Position, all, pure_ok]
    simp [Valid, Positions, form, plan, fixedInput, and_assoc, exists_and_left]
    exact fun _ _ => eq_comm
  · have no : ¬Valid env pub d fn b := fun h => yes (h.shape first)
    simp only [yes, ↓reduceIte, no, false_and, iff_false]
    intro absurd
    cases absurd

private theorem ignored (missing : candidate d = none) : Elaboration.Templates.header env pub path d = .ok none := by
  unfold candidate at missing
  unfold Elaboration.Templates.header
  cases e : d.value <;> try rfl
  rename_i fn
  cases h : fn.typeParameters[0]? <;> simp [e,h] at missing
  simp [h, pure, Except.pure]

theorem header_iff (env : TypeEnv) (pub : Visible) (path : String) (d : Decl) (out : Option NumericTemplate) :
    Elaboration.Templates.header env pub path d = .ok out ↔ Legal env pub d ∧ out = described env path d := by
  cases h : candidate d with
  | none => simp [Legal, described, h, ignored h, eq_comm]
  | some pair =>
    obtain ⟨fn,b⟩ := pair
    rw [chosen h]
    simp [Legal, described, h]

end ViveProofs.Inference.Templates
