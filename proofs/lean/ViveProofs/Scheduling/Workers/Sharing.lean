-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Inputs

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency

abbrev Group := Array ViewUse
abbrev Groups := Array Group

/-- ViewUse lists correspond to the workers in source order, including
    the foreground worker when present. -/
inductive Readers (env : TypeEnv) (fn : CheckedFunction) : List Worker → List Group → Prop where
  | nil : Readers env fn [] []
  | cons (head : Reader env fn w.call views) (tail : Readers env fn ws groups) :
      Readers env fn (w::ws) (views::groups)

theorem Readers.worker (ok : Readers env fn workers groups) (hit : w ∈ workers) :
    ∃ views ∈ groups, Reader env fn w.call views := by
  induction ok with
  | nil => cases hit
  | cons read _ ih =>
    rcases List.mem_cons.mp hit with rfl|hit
    · exact ⟨_,by simp,read⟩
    · obtain ⟨xs,seen,read⟩ := ih hit
      exact ⟨xs,by simp [seen],read⟩

theorem Readers.group (ok : Readers env fn workers groups) (hit : views ∈ groups) :
    ∃ w ∈ workers, Reader env fn w.call views := by
  induction ok with
  | nil => cases hit
  | cons read _ ih =>
    rcases List.mem_cons.mp hit with rfl|hit
    · exact ⟨_,by simp,read⟩
    · obtain ⟨xs,seen,read⟩ := ih hit
      exact ⟨xs,by simp [seen],read⟩

private theorem readers (ws : List Worker) (groups : List Group) :
    ws.mapM (fun w => captures env fn w.call) = .ok groups ↔ Readers env fn ws groups := by
  induction ws generalizing groups with
  | nil => constructor <;> intro h <;> cases h <;> constructor
  | cons w ws ih =>
    rw [List.mapM_cons]
    simp only [binds,captures_iff,ih,pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro ⟨_,h,_,tail,rfl⟩; exact .cons h tail
    · intro h; cases h with | cons x xs => exact ⟨_,x,_,xs,rfl⟩

private theorem read_groups (ws : Array Worker) (groups : Groups) :
    ws.mapM (fun w => captures env fn w.call) = .ok groups ↔ Readers env fn ws.toList groups.toList := by
  rw [←readers,←Array.toList_mapM]
  cases ws.mapM (fun w => captures env fn w.call) <;> simp [Functor.map,Except.map]

def Agrees (fn : CheckedFunction) (a b : ViewUse) :=
  a.1 = b.1 ∧ origin fn a.2 = origin fn b.2

def Single (groups : Groups) := ∀ xs ∈ groups, xs.size = 1

def Words (groups : Groups) := ∃ c ∈ groups.flatten, c.1 = .view .words

/-- All views have one kind and one original binding. If any worker
    reads words, every worker has exactly one view. -/
def Shared (fn : CheckedFunction) (groups : Groups) :=
  (∀ a ∈ groups.flatten, ∀ b ∈ groups.flatten, Agrees fn a b) ∧ (Words groups → Single groups)

private theorem agree_first (hit : c ∈ groups.flatten) :
    Shared fn groups ↔ (∀ a ∈ groups.flatten, Agrees fn a c) ∧ (c.1 = .view .words → Single groups) := by
  constructor
  · exact fun h => ⟨fun a ha => h.1 a ha _ hit,fun w => h.2 ⟨_,hit,w⟩⟩
  · rintro ⟨same,words⟩
    refine ⟨?_,fun ⟨a,ha,w⟩ => words ((same a ha).1.symm.trans w)⟩
    intro a ha b hb
    exact ⟨(same a ha).1.trans (same b hb).1.symm,(same a ha).2.trans (same b hb).2.symm⟩

private def conflict (fn : CheckedFunction) (ty : Ty) (root : Token) (a : ViewUse) :=
  a.1 != ty || origin fn a.2 != origin fn root

private theorem mismatch (fn) (ty) (root) (xs : Group) :
    xs.find? (conflict fn ty root) = none ↔ ∀ a ∈ xs, Agrees fn a (ty,root) := by
  simp [Array.find?_eq_none,conflict,Agrees]

theorem sharing_iff (fn) (tok) (groups : Groups) :
    sharing fn tok groups = .ok () ↔ Shared fn groups := by
  unfold sharing
  dsimp only
  cases h : groups.flatten[0]? with
  | none =>
    have absent (xs : Group) (no : xs[0]? = none) : xs = #[] := by simpa using no
    have empty := absent _ h
    simp [empty,Shared,Words,pure,Except.pure]
  | some capture =>
    obtain ⟨ty,root⟩ := capture
    rw [agree_first (Array.mem_of_getElem? h),←mismatch]
    dsimp only
    cases s : groups.flatten.find? (conflict fn ty root) with
    | none =>
      have kinds : groups.flatten.all (fun a => a.1 == ty) := Array.all_eq_true_iff_forall_mem.mpr
        (fun a ha => beq_iff_eq.mpr ((mismatch ..).mp s a ha).1)
      change groups.flatten.all (fun (kind,_) => kind == ty) = true at kinds
      unfold conflict at s
      simp only [kinds]
      simp [s,condition,Single,Array.all_eq_true_iff_forall_mem,-Array.all_eq_true,pure,Except.pure,failAt]
    | some val =>
      obtain ⟨_,_⟩ := val
      unfold conflict at s
      simp [s,condition,pure,Except.pure,failAt]

theorem Readers.incoming {groups : Groups} (ok : Readers env fn workers groups.toList) (hit : c ∈ groups.flatten) :
    IsView c.1 ∧ Root fn c.2 := by
  obtain ⟨views,mem,read⟩ := Array.mem_flatten.mp hit
  obtain ⟨_,_,_,_,_,_,inputs⟩ := ok.group (Array.mem_toList.mpr mem)
  obtain ⟨_,_,_,kind,_,ref⟩ := inputs.origin (Array.mem_toList.mpr read)
  exact ⟨kind,ref⟩

/-- A scope either copies every operand or shares a single original
    readonly formal. The identity comes from the binding site. -/
def Together (fn : CheckedFunction) (groups : Groups) :=
  groups.flatten = #[] ∨ ∃ p ∈ (functionDecl fn).params, ∃ kind, p.mode = .view ∧ IsView kind ∧
    (∀ a ∈ groups.flatten, a.1 = kind ∧ origin fn a.2 = some p.name.toSite.key) ∧
    (kind = .view .words → Single groups)

theorem Readers.together {groups : Groups} (read : Readers env fn workers groups.toList) :
    Shared fn groups ↔ Together fn groups := by
  by_cases empty : groups.flatten = #[]
  · simp [empty,Together,Shared,Words]
  have present (xs : Group) (h : xs ≠ #[]) : ∃ c, c ∈ xs := by
    have pos : 0 < xs.size := Nat.pos_of_ne_zero (by simpa using h)
    exact ⟨_,Array.getElem_mem pos⟩
  obtain ⟨c,hit⟩ := present _ empty
  rw [agree_first hit]
  constructor
  · rintro ⟨same,words⟩
    obtain ⟨view,p,seen,mode,ref⟩ := read.incoming hit
    refine .inr ⟨p,seen,_,mode,view,?_,words⟩
    exact fun a ha => ⟨(same _ ha).1,(same _ ha).2.trans ref⟩
  · rintro (no|⟨p,_,kind,_,_,all,words⟩)
    · exact (empty no).elim
    · have root := all c hit
      exact ⟨fun a ha => ⟨(all a ha).1.trans root.1.symm,(all a ha).2.trans root.2.symm⟩,
        fun h => words (root.1.symm.trans h)⟩

def ReadPolicy (env : TypeEnv) (fn : CheckedFunction) (ws : Array Worker) :=
  ∃ groups : Groups, Readers env fn ws.toList groups.toList ∧ Together fn groups

theorem check_views_iff (env fn tok ws) : checkViews env fn tok ws = .ok () ↔ ReadPolicy env fn ws := by
  simp only [checkViews,binds,read_groups,sharing_iff]
  constructor
  · rintro ⟨xs,read,ok⟩; exact ⟨xs,read,read.together.mp ok⟩
  · rintro ⟨xs,read,ok⟩; exact ⟨xs,read,read.together.mpr ok⟩

open Scope.Windows (TypedAt)

def ReadAt (fn : CheckedFunction) (ws : Array Worker) (e : Expr) (t : Ty) :=
  ∃ w ∈ ws, ∃ target args, w.call = .call target args ∧ e ∈ args ∧ TypedAt fn e t ∧ IsView t

private theorem type_eq (a : TypedAt fn e t) (b : TypedAt fn e u) : t = u :=
  Except.ok.inj ((typed_iff.mpr a).symm.trans (typed_iff.mpr b))

theorem Readers.borrow {ws : Array Worker} {groups : Groups} (rs : Readers env fn ws.toList groups.toList)
    (read : ReadAt fn ws e t) : ∃ token, e = .name token ∧ (t,token) ∈ groups.flatten := by
  obtain ⟨w,mem,name,xs,call,hit,ty,view⟩ := read
  obtain ⟨ys,ymem,_,_,same,_,inputs⟩ := rs.worker (Array.mem_toList.mpr mem)
  cases (Expr.call.inj (call.symm.trans same)).2
  rcases inputs.operand (Array.mem_toList.mpr hit) with ⟨_,id,val⟩|⟨⟨v,token⟩,seen,id,_,arg,_⟩
  · cases type_eq ty id
    exact (val.not_view view).elim
  · cases type_eq ty id
    exact ⟨token,arg,Array.mem_flatten.mpr ⟨ys,Array.mem_toList.mp ymem,Array.mem_toList.mp seen⟩⟩

/-- Every operand typed as a view in this scope is a plain name.
    They all denote a single view formal of the parent function. -/
theorem ReadPolicy.one_root (policy : ReadPolicy env fn ws) (any : ReadAt fn ws e t) :
    ∃ p, ∀ e' t', ReadAt fn ws e' t' → t' = t ∧ ∃ token, e' = .name token ∧ PointsTo fn p token := by
  obtain ⟨groups,read,all⟩ := policy
  obtain ⟨_,_,hit⟩ := read.borrow any
  rcases all with empty|⟨p,member,_,mode,_,same,_⟩
  · simp [empty] at hit
  · refine ⟨p,?_⟩
    intro arg kind h
    obtain ⟨token,expr,seen⟩ := read.borrow h
    exact ⟨(same _ seen).1.trans (same _ hit).1.symm,token,expr,member,mode,(same _ seen).2⟩

def viewOperand (fn : CheckedFunction) (e : Expr) := (fn.exprs[e.site.key]?).any (fun info => readonly info.type)

private theorem operand_kind (ty : TypedAt fn e t) : viewOperand fn e = readonly t := by
  obtain ⟨info,stored,rfl⟩ := ty
  simp [viewOperand,stored]

theorem Inputs.count (h : Inputs env fn args views) : args.countP (viewOperand fn) = views.length := by
  induction h with
  | nil => rfl
  | value val _ ih =>
    obtain ⟨_,ty,ok⟩ := val
    simp [List.countP_cons,operand_kind ty,readonly_iff,ok.not_view,ih]
  | borrow arg _ ih =>
    simp [List.countP_cons,operand_kind arg.1,readonly_iff,arg.2.1,ih]

/-- If any capture reads words, each worker receives the word root
    exactly once, counting repeated occurrences of an operand. -/
theorem ReadPolicy.word_reader (policy : ReadPolicy env fn ws) (any : ReadAt fn ws e (.view .words))
    (worker : w ∈ ws) (call : w.call = .call name args) : args.toList.countP (viewOperand fn) = 1 := by
  obtain ⟨groups,read,all⟩ := policy
  obtain ⟨token,_,mem⟩ := read.borrow any
  have one := (read.together.mpr all).2 ⟨_,mem,rfl⟩
  obtain ⟨ys,ymem,_,_,same,_,inputs⟩ := read.worker (Array.mem_toList.mpr worker)
  cases (Expr.call.inj (call.symm.trans same)).2
  exact inputs.count.trans (one ys (Array.mem_toList.mp ymem))

end ViveProofs.Scheduling.Workers
