-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Equations

/-! A source derivation with context-independent call heads witnesses
    the syntactic profile required by discovery. Its lexical reads
    are bound and its constructor or procedure has the right arity. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery (Names Contract Value Static Script Step Block Language Unambiguous)

def clear (lang : Language) (hs : Discovery.Contracts) : Discovery.Contracts :=
  fun t args result => Unambiguous lang t ∧ hs t args result

def NamesWithin (scope : Names) (keys : List String) := ∀ k ty, scope k = some ty → k ∈ keys

theorem NamesWithin.bind (h : NamesWithin Γ keys) (name : String) (ty : Ty) :
    NamesWithin (Discovery.bindName Γ name ty) (name :: keys) := by
  intro k t hit
  by_cases eq : name = k
  · simp [eq]
  · exact List.mem_cons_of_mem _ (h k t (by simpa [Discovery.bindName, eq] using hit))

theorem initial_names (f : Signature) (σ : Assignment) :
    NamesWithin (Discovery.formals f σ) (Discovery.paramKeys f) := by
  have each (ps : List Formal) (Γ : Names) (keys) (ok : NamesWithin Γ keys) :
      NamesWithin (ps.foldl (fun ns p => Discovery.bindName ns p.1.text (σ p.2.1)) Γ)
        (ps.foldl (fun ks p => p.1.text :: ks) keys) := by
    induction ps generalizing Γ keys with
    | nil => exact ok
    | cons x ps ih => exact ih _ _ (ok.bind _ _)
  exact each _ _ _ (by simp [NamesWithin])

private theorem zip_includes (count : xs.length = ys.length) (mem : a ∈ xs) : ∃ b, (a, b) ∈ List.zip xs ys := by
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem mem
  have bound : i < (xs.zip ys).length := by simp [← count, h]
  exact ⟨ys[i], List.getElem_zip (h := bound) ▸ List.getElem_mem bound⟩

theorem term_support (h : Value (clear lang (Contract lang σ)) Γ e ty) :
    Value (Contract lang σ) Γ e ty ∧ ∀ keys, NamesWithin Γ keys → Static lang keys e := by
  induction h with
  | name hit => exact ⟨.name hit, fun _ scope => .name (scope _ _ hit)⟩
  | number => exact ⟨.number, fun _ _ => .number⟩
  | boolean => exact ⟨.boolean, fun _ _ => .boolean⟩
  | launch _ ih => exact ⟨.launch ih.1, fun ks ok => .launch (ih.2 ks ok)⟩
  | await _ ih => exact ⟨.await ih.1, fun ks ok => .await (ih.2 ks ok)⟩
  | unary _ op ih => exact ⟨.unary ih.1 op, fun ks ok => .unary (ih.2 ks ok)⟩
  | binary _ _ op lhs rhs => exact ⟨.binary lhs.1 rhs.1 op, fun ks ok => .binary (lhs.2 ks ok) (rhs.2 ks ok)⟩
  | @call _ inputs _ args signature arity _ children =>
    obtain ⟨single, sig⟩ := signature
    refine ⟨.call sig arity (fun p mem => (children p mem).1), ?_⟩
    intro ks bound
    have each (a : Expr) (mem : a ∈ args) : Static lang ks a := by
      obtain ⟨b, hit⟩ := zip_includes (ys := inputs) (by simpa using arity) (Array.mem_toList.mpr mem)
      exact (children (a,b) hit).2 ks bound
    cases sig with
    | lanes head op _ => exact .lanes single head ⟨_, op, by simpa using arity⟩ each
    | procedure head => exact .procedure single head (by simpa [Discovery.actualTypes] using arity) each
    | template head _ => exact .template single head (by simpa using arity) each
    | record head => exact .record single head (by simpa using arity) each
    | conversion head _ =>
      obtain ⟨a, rfl⟩ := Array.size_eq_one_iff.mp arity
      exact .conversion single head (each a (by simp))

def Covers (lang : Language) (Γ : Names) (body : List Stmt) (Δ : Names) :=
  ∀ keys, NamesWithin Γ keys → ∃ last, Script lang keys body last ∧ NamesWithin Δ last

private def Introduces (lang : Language) (Γ : Names) (st : Stmt) (Δ : Names) :=
  ∀ keys, NamesWithin Γ keys → ∃ last, NamesWithin Δ last ∧
    ∀ tail final, Script lang last tail final → Script lang keys (st :: tail) final

theorem block_support (h : Block lang (clear lang (Contract lang σ)) result Γ body Δ) :
    Block lang (Contract lang σ) result Γ body Δ ∧ Covers lang Γ body Δ := by
  induction h using Block.rec (motive_1 := fun g t d _ =>
    Step lang (Contract lang σ) result g t d ∧ Introduces lang g t d) with
  | bind init anchor =>
    obtain ⟨arg, shape⟩ := term_support init
    exact ⟨.bind arg anchor, fun keys ok => ⟨_, ok.bind _ _, fun _ _ tail => .bind (shape keys ok) tail⟩⟩
  | capture init =>
    obtain ⟨arg, shape⟩ := term_support init
    exact ⟨.capture arg, fun keys ok => ⟨_, ok.bind _ _, fun _ _ tail => .capture (shape keys ok) tail⟩⟩
  | ret val =>
    obtain ⟨arg, shape⟩ := term_support val
    exact ⟨.ret arg, fun keys ok => ⟨_, ok, fun _ _ tail => .ret (shape keys ok) tail⟩⟩
  | bare => exact ⟨.bare, fun _ ok => ⟨_, ok, fun _ _ tail => .bare tail⟩⟩
  | transfer => exact ⟨.transfer, fun _ ok => ⟨_, ok, fun _ _ tail => .transfer tail⟩⟩
  | branch cond _ _ left right =>
    obtain ⟨arg, shape⟩ := term_support cond
    refine ⟨.branch arg left.1 right.1, ?_⟩
    intro keys ok
    obtain ⟨_, l, _⟩ := left.2 keys ok
    obtain ⟨_, r, _⟩ := right.2 keys ok
    exact ⟨_, ok, fun _ _ tail => .branch (shape keys ok) l r tail⟩
  | loop cond _ inside =>
    obtain ⟨arg, shape⟩ := term_support cond
    refine ⟨.loop arg inside.1, ?_⟩
    intro keys ok
    obtain ⟨_, sub, _⟩ := inside.2 keys ok
    exact ⟨_, ok, fun _ _ tail => .loop (shape keys ok) sub tail⟩
  | count limit _ inside =>
    obtain ⟨arg, shape⟩ := term_support limit
    refine ⟨.count arg inside.1, ?_⟩
    intro keys ok
    obtain ⟨_, sub, _⟩ := inside.2 _ (ok.bind _ _)
    exact ⟨_, ok, fun _ _ tail => .count (shape keys ok) sub tail⟩
  | nested _ inside =>
    refine ⟨.nested inside.1, ?_⟩
    intro keys ok
    obtain ⟨_, sub, _⟩ := inside.2 keys ok
    exact ⟨_, ok, fun _ _ tail => .taskScope sub tail⟩
  | nil => exact ⟨.nil, fun _ ok => ⟨_, .nil, ok⟩⟩
  | cons _ _ first rest =>
    refine ⟨.cons first.1 rest.1, ?_⟩
    intro keys ok
    obtain ⟨mid, valid, join⟩ := first.2 keys ok
    obtain ⟨last, shape, end_⟩ := rest.2 mid valid
    exact ⟨last, join _ _ shape, end_⟩

end ViveProofs.Inference.Headers
