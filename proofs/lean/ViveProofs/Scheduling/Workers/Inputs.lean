-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Payload
import ViveProofs.Scheduling.Scope.Windows.Check

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open Scope.Windows (TypedAt)

theorem binds {a : Except String α} {f : α → Except String β} :
    (a >>= f) = .ok x ↔ ∃ y, a = .ok y ∧ f y = .ok x := by
  cases a <;> simp [Bind.bind,Except.bind]

theorem condition {p : Prop} [Decidable p] {yes no : Except String α} :
    (if p then yes else no) = .ok x ↔ (p ∧ yes = .ok x) ∨ (¬p ∧ no = .ok x) := by
  split <;> simp_all

def IsView (t : Ty) := t = .view .bytes ∨ t = .view .words

theorem readonly_iff (t : Ty) : readonly t ↔ IsView t := by
  cases t <;> simp [readonly,IsView]
  rename_i kind
  cases kind <;> simp

theorem Copyable.not_view (h : Copyable env t) : ¬ IsView t := by
  cases h <;> simp [IsView]

theorem typed_iff : typeAt fn e = .ok t ↔ TypedAt fn e t := by
  unfold typeAt TypedAt
  cases fn.exprs[e.site.key]? <;> simp [pure,Except.pure,failAt]

def PointsTo (fn : CheckedFunction) (param : ParamDecl) (t : Token) :=
  param ∈ (functionDecl fn).params ∧ param.mode = .view ∧ origin fn t = some param.name.toSite.key

def Root (fn : CheckedFunction) (t : Token) := ∃ p, PointsTo fn p t

theorem incoming_iff : incoming fn t ↔ Root fn t := by
  simp only [incoming,Array.any_eq_true',Bool.and_eq_true,Scope.Windows.mode_iff,beq_iff_eq]
  rfl

theorem root_iff : captureRoot fn e = .ok t ↔ e = .name t ∧ Root fn t := by
  cases e <;> simp [captureRoot,condition,incoming_iff,failAt,Bind.bind,Except.bind,pure,Except.pure]
  constructor <;> rintro ⟨h,k⟩
  · exact ⟨k,k ▸ h⟩
  · exact ⟨h.symm ▸ k,h⟩

def Value (env : TypeEnv) (fn : CheckedFunction) (e : Expr) :=
  ∃ t, TypedAt fn e t ∧ Copyable env t

def Borrow (fn : CheckedFunction) (e : Expr) (c : ViewUse) :=
  TypedAt fn e c.1 ∧ IsView c.1 ∧ e = .name c.2 ∧ Root fn c.2

theorem capture_iff : capture env fn xs arg = .ok ys ↔
    (Value env fn arg ∧ ys = xs) ∨ ∃ c, Borrow fn arg c ∧ ys = xs.push c := by
  unfold capture
  simp [condition,binds,typed_iff,root_iff,readonly_iff,copyable_iff,Borrow,Value,pure,Except.pure,failAt]
  constructor
  · rintro ⟨t,ty,⟨view,v,⟨name,ref⟩,rfl⟩|⟨_,ok,rfl⟩⟩
    · exact .inr ⟨t,v,⟨ty,view,name,ref⟩,rfl⟩
    · exact .inl ⟨⟨t,ty,ok⟩,rfl⟩
  · rintro (⟨⟨t,ty,ok⟩,rfl⟩|⟨t,v,⟨ty,view,name,ref⟩,rfl⟩)
    · exact ⟨t,ty,.inr ⟨ok.not_view,ok,rfl⟩⟩
    · exact ⟨t,ty,.inl ⟨view,v,⟨name,ref⟩,rfl⟩⟩

/-- The views retain their order and multiplicity. A copied value adds
    no shared root. -/
inductive Inputs (env : TypeEnv) (fn : CheckedFunction) : List Expr → List ViewUse → Prop where
  | nil : Inputs env fn [] []
  | value (arg : Value env fn e) (rest : Inputs env fn xs ys) : Inputs env fn (e::xs) ys
  | borrow (arg : Borrow fn e c) (rest : Inputs env fn xs ys) : Inputs env fn (e::xs) (c::ys)

theorem Inputs.operand (inputs : Inputs env fn xs ys) (mem : e ∈ xs) :
    Value env fn e ∨ ∃ c ∈ ys, Borrow fn e c := by
  induction inputs with
  | nil => cases mem
  | value val _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact .inl val
    · exact ih mem
  | borrow arg _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact .inr ⟨_,by simp,arg⟩
    · rcases ih mem with h|⟨c,mem,ref⟩
      · exact .inl h
      · exact .inr ⟨c,by simp [mem],ref⟩

theorem Inputs.origin (inputs : Inputs env fn xs ys) (mem : c ∈ ys) :
    ∃ e ∈ xs, Borrow fn e c := by
  induction inputs with
  | nil => cases mem
  | value _ _ ih =>
    obtain ⟨e,hit,ref⟩ := ih mem
    exact ⟨e,by simp [hit],ref⟩
  | borrow arg _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,by simp,arg⟩
    · obtain ⟨e,hit,ref⟩ := ih mem
      exact ⟨e,by simp [hit],ref⟩

private theorem collect (args : List Expr) (base : Array ViewUse) :
    args.foldlM (capture env fn) base = .ok out ↔
      ∃ views, Inputs env fn args views ∧ out.toList = base.toList ++ views := by
  induction args generalizing base with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[],.nil,by simp⟩
    · rintro ⟨_,h,eq⟩
      cases h
      have same : out = base := by simpa using eq
      cases same
      rfl
  | cons a xs ih =>
    rw [List.foldlM_cons,binds]
    simp only [capture_iff,ih]
    constructor
    · rintro ⟨_,⟨value,rfl⟩|⟨c,borrow,rfl⟩,views,rest,eq⟩
      · exact ⟨_,.value value rest,eq⟩
      · exact ⟨_,.borrow borrow rest,by simpa using eq⟩
    · rintro ⟨views,all,eq⟩
      cases all with
      | value arg rest => exact ⟨_,.inl ⟨arg,rfl⟩,_,rest,eq⟩
      | borrow arg rest => exact ⟨_,.inr ⟨_,arg,rfl⟩,_,rest,by simpa using eq⟩

def Reader (env : TypeEnv) (fn : CheckedFunction) (e : Expr) (views : Array ViewUse) :=
  ∃ t xs, e = .call t xs ∧ Value env fn e ∧ Inputs env fn xs.toList views.toList

theorem captures_iff : captures env fn e = .ok views ↔ Reader env fn e views := by
  cases e <;> simp [captures,Reader,Value,condition,binds,typed_iff,copyable_iff,
    ←Array.foldlM_toList,collect,pure,Except.pure,failAt,and_assoc,exists_and_left]
  simp only [←and_assoc,exists_and_right]

end ViveProofs.Scheduling.Workers
