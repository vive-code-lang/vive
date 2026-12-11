-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Rewrite.Scopes
import ViveProofs.Effects.Link

namespace ViveProofs.Effects.Link
open Vive.Surface
open ViveProofs.Surface.Rewrite

def identity : NameRewrite := { call := Except.ok, annotation := Except.ok }

private theorem optional (ann : Option Token) : Optional (observed identity).annotation ann ann := by
  cases ann <;> first | trivial | rfl

private theorem each {r : α → α → Prop} (h : ∀ x ∈ xs, r x x) : Each r xs xs :=
  fun _ m _ => h _ (Array.getElem_mem m)

private theorem identical :
    (∀ x, Expression (observed identity) x x) ∧ (∀ st, Statement (observed identity) st st) ∧
    (∀ arm, CaseArm (observed identity) arm arm) ∧ (∀ arm, ValueArm (observed identity) arm arm) := by
  apply NameRewrite.expr.mutual_induct
    (fun x => Expression (observed identity) x x) (fun s => Statement (observed identity) s s)
    (fun a => CaseArm (observed identity) a a) (fun a => ValueArm (observed identity) a a)
  all_goals intros
  all_goals constructor
  all_goals first | assumption | rfl | exact optional _ | exact each (by assumption)

theorem identity_block (xs : Array Stmt) : Block (observed identity) xs xs :=
  ⟨rfl,each (fun _ _ => identical.2.1 _)⟩

/-- The resolver for this body, including its local type parameters.
    A single unqualified unit keeps its authored references. -/
def engine (g : ModuleGraph) (u : UnitSource) (src : FunctionDecl) :=
  let ns := Resolve.Names.collect g
  if ns.qualifiedTypes then Resolve.rewrite ns (ns.modules.get! u.parsed.name.text) src.typeParameters
  else identity

private theorem lane (hit : Lanes.resolve? t alias = some u) : t.toSite = u.toSite := by
  unfold Lanes.resolve? at hit
  split at hit <;> cases hit
  rfl

private theorem constructor_site (hit : NameRewrite.constructor? find t = some u) : t.toSite = u.toSite := by
  simp only [NameRewrite.constructor?,bind,Option.bind_eq_some] at hit
  obtain ⟨_,_,_,_,_,_,done_⟩ := hit
  cases Option.some.inj done_; rfl

private theorem call (done_ : Resolve.callName names scope_ t = .ok u) : t.toSite = u.toSite := by
  unfold Resolve.callName at done_
  cases found : Lanes.resolve? t (scope_.imports.contains "lane") <;> simp only [found] at done_
  case some => cases done_; exact lane found
  simp only [pure_bind] at done_
  cases read : Resolve.member names scope_ t <;> simp only [read] at done_
  case error =>
    split at done_
    · rename_i tag picked
      cases done_; exact constructor_site picked
    · contradiction
  obtain ⟨⟨mod,n,d⟩,_,done_⟩ := Vive.Core.Result.bind_ok done_
  dsimp only at done_
  cases d <;> repeat' first | (cases done_; rfl) | contradiction | split at done_

theorem engine_sites (g u src) : Sites (observed (engine g u src)) := by
  intro t v run
  change (engine g u src).call t = .ok v at run
  unfold engine at run
  dsimp only at run
  split at run
  · unfold Resolve.rewrite at run
    dsimp only at run
    split at run
    · cases run; rfl
    · exact call run
  · cases run; rfl

private theorem declaration (src : d.value = .function before) (body : before.body = .statements xs)
    (run : Resolve.declaration ns owner d = .ok r) (made : r.value = .function after) :
    ∃ ys, after.body = .statements ys ∧ Block (observed (Resolve.rewrite ns owner before.typeParameters)) xs ys := by
  unfold Resolve.declaration at run
  dsimp only at run
  rw [src] at run
  dsimp only at run
  rw [body] at run
  repeat' first
    | simp only [pure_bind] at run
    | obtain ⟨_,step,run⟩ := Vive.Core.Result.bind_ok run
  cases Except.ok.inj run
  cases DeclValue.function.inj made
  exact ⟨_,rfl,block (by assumption)⟩

theorem Renamed.statements (h : Renamed g u d fn) (src : d.value = .function before)
    (body : before.body = .statements xs) :
    ∃ ys, fn.body = .statements ys ∧ Block (observed (engine g u before)) xs ys := by
  obtain ⟨r,read,shape⟩ := h
  unfold Symbols.rename at read
  unfold engine
  dsimp only at *
  split at read
  · rename_i qualified
    rw [if_pos qualified]
    exact declaration src body read shape
  · rename_i local_
    rw [if_neg local_]
    cases Except.ok.inj read
    cases DeclValue.function.inj (src.symm.trans shape)
    exact ⟨xs,body,identity_block xs⟩

/-- The ordered statement relation of the exact renaming pass after
    projection expansion. This also applies to a pair of nested blocks. -/
def Renaming (g : ModuleGraph) (provider : Option Provider.Catalog) (opts : Frontend.Options)
    (u : UnitSource) (src : FunctionDecl) (xs ys : Array Stmt) :=
  ∃ expanded, Expanded g provider opts expanded ∧ Block (observed (engine {g with modules := expanded} u src)) xs ys

theorem Renaming.read (h : Renaming g provider opts u src xs ys) (run : Expanded g provider opts expanded) :
    Block (observed (engine {g with modules := expanded} u src)) xs ys := by
  obtain ⟨_,first,mapped⟩ := h
  cases Except.ok.inj (run.symm.trans first)
  exact mapped

theorem Renaming.unique (a : Renaming g provider opts u src xs ys) (b : Renaming g provider opts u src xs zs) :
    ys = zs := by
  obtain ⟨expanded,run,left⟩ := a
  have right := b.read run
  let r := engine {g with modules := expanded} u src
  have eq := (block_iff (observing r) xs ys).mpr left
  exact Except.ok.inj (eq.symm.trans ((block_iff (observing r) xs zs).mpr right))

theorem Published.statements (h : Published g provider opts unit d f m row fn)
    (body : f.body = .statements xs) : ∃ ys, fn.body = .statements ys ∧ Renaming g provider opts unit f xs ys := by
  have direct : Forward.Terminal f := by simp [Forward.Terminal,body]
  obtain ⟨units,read,renamed⟩ := h.translated direct
  obtain ⟨ys,shape,mapped⟩ := renamed.statements h.source.value body
  exact ⟨ys,shape,units,read,mapped⟩

end ViveProofs.Effects.Link
