-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Qualifiers.Private
import ViveProofs.Effects.Package.Qualifiers.Closure

/-! The typed package signature takes precedence over a synthesized
    frame import. Its lexical qualified name stays free in the private
    lookup table used by the final physical rewrite. -/
namespace ViveProofs.Effects.Package.Qualifiers
open Vive.Surface Vive.Surface.Package
open Claims (Context)
open LocalUnits (Bindings bindFrame FileScope fileScope)
open Std (HashMap)
abbrev Imports := Array (Decl × String)

def Clear (name : String) (rows : Imports) := ∀ d ∈ rows, d.1.name.text ≠ name

theorem Clear.push (h : Clear n xs) (ok : d.1.name.text ≠ n) : Clear n (xs.push d) := by
  intro v mem
  rcases Array.mem_push.mp mem with old | rfl
  · exact h v old
  · exact ok

theorem excluded {ctx : Context} (has : ∀ t, ctx.resolve (textToken n) = .ok t → f t.text = none) :
    Clear n (valueImports ctx u f) := by
  unfold valueImports
  dsimp only [Id.run,bind,pure]
  rw [Std.HashSet.forIn_eq_forIn_toList]
  refine traversal (p := Clear n) ?_ (by simp [Clear])
  intro name _ prev ok
  dsimp only
  by_cases same : name = n
  · subst name
    cases slot : ctx.resolve (textToken n) with
    | error e => simp only [slot,Except.toOption]; split <;> exact ⟨prev,rfl,ok⟩
    | ok t => simp only [slot,Except.toOption,has t slot]; split <;> exact ⟨prev,rfl,ok⟩
  repeat' first | split | exact ⟨prev,rfl,ok⟩
  exact ⟨_,rfl,ok.push same⟩

theorem no_frame (ref : Refers i.scope m name dst n) (coh : Coherent i.scope) (mem : n ∈ dst.members)
    (present : memberName dst.package dst.name n ∈ env.signatures) (labels : Labels u)
    (file_ : fileScope i m file u = .ok view) : Clear name (view.imports u env deps) := by
  obtain ⟨s,owner,_,plain⟩ := file_names labels file_
  have once : Refers view.names.scope view.names.owner name dst n := by rwa [s,owner]
  have none_ : name ∉ view.names.privateNames := fun h => ref.different (plain _ h) rfl
  unfold FileScope.imports
  apply excluded
  intro t read
  have eq := Refers.key (t := textToken name) once (s.symm ▸ coh) mem none_ read
  simp [eq,HashMap.mem_iff_contains.mp present]

private theorem bound {xs : List (Decl × String)} {state : Bindings}
    (prior : Keys p state.calls) (clear_ : ∀ d ∈ xs, p d.1.name.text) :
    Keys p (xs.foldl (bindFrame m file) state).calls := by
  induction xs generalizing state with
  | nil => exact prior
  | cons d ds ih => exact ih (prior.insert (clear_ _ (.head _))) (fun _ mem => clear_ _ (.tail _ mem))

private theorem overlay {xs : List (String × String)} {ns : Claims.Names}
    (prior : Keys p ns) (extra : ∀ x ∈ xs, p x.1) :
    Keys p (xs.foldl (fun ns x => ns.insert x.1 x.2) ns) := by
  induction xs generalizing ns with
  | nil => exact prior
  | cons d ds ih => exact ih (prior.insert (extra _ (.head _))) (fun _ mem => extra _ (.tail _ mem))

theorem private_keys {extra : Imports} (base : Sources p u) (ok : ∀ d ∈ extra, p d.1.name.text) :
    Keys p (linkContext s m file (LocalUnits.bundle u extra) (Preparation.calls m file extra)).privateNames := by
  have names : Keys p (Preparation.calls m file extra) := by
    unfold Preparation.calls LocalUnits.bindings
    rw [←Array.foldl_toList]
    exact bound (by simp [Keys]) (fun _ h => ok _ (Array.mem_toList.mp h))
  have declarations : Sources p (LocalUnits.bundle u extra) := by
    intro d seen fn
    rcases Array.mem_append.mp seen with hit|hit
    · exact base d hit fn
    obtain ⟨r,mem,rfl⟩ := Array.mem_map.mp hit
    exact ok _ mem
  unfold linkContext
  rw [HashMap.fold_eq_foldl_toList]
  refine overlay (keys declarations) ?_
  rintro ⟨k,v⟩ hit
  have read := HashMap.mem_toList_iff_getElem?_eq_some.mp hit
  exact names _ (by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,read])

theorem unbound (ref : Refers i.scope c.owner name dst n) (coh : Coherent i.scope) (mem : n ∈ dst.members)
    (present : memberName dst.package dst.name n ∈ env.signatures) (labels : Labels u)
    (file_ : fileScope i c.owner c.file u = .ok fs) : name ∉ (Claims.ctx i env deps c u fs).privateNames := by
  have raw : Sources (· ≠ name) (Prototypes.bodies c.owner u) := fun d seen fn =>
    ref.different (simple labels d (Prototypes.mem_body.mp seen).1 fn)
  have extra := no_frame (deps := deps) ref coh mem present labels file_
  exact fun h => private_keys raw extra _ h rfl

end ViveProofs.Effects.Package.Qualifiers
