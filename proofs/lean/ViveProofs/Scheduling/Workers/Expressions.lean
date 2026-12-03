-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Inputs

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open Scope.Windows (TypedAt ParentRoot)

namespace Tree

inductive Contains (children : α → Array α) : α → α → Prop where
  | here : Contains children root root
  | through (step : child ∈ children root) (rest : Contains children child leaf) : Contains children root leaf

def Every (children : α → Array α) (rule : α → Prop) (root : α) :=
  ∀ leaf, Contains children root leaf → rule leaf

theorem Every.child (h : Every children rule root) (step : x ∈ children root) : Every children rule x :=
  fun leaf rest => h leaf (.through step rest)

theorem Every.at_root (h : Every children rule root) : rule root := h _ .here

theorem step {children : α → Array α} {rule : α → Prop} :
    Every children rule root ↔ rule root ∧ ∀ child ∈ children root, Every children rule child := by
  constructor
  · exact fun h => ⟨h.at_root,fun _ step => h.child step⟩
  · rintro ⟨local_,children⟩ leaf here
    cases here with
    | here => exact local_
    | through edge rest => exact children _ edge _ rest

theorem exact_check {children : α → Array α} {check rule : α → Prop} (size : α → Nat)
    (smaller : ∀ x y, y ∈ children x → size y < size x)
    (unfolding : ∀ x, check x ↔ rule x ∧ ∀ y ∈ children x, check y) (x : α) :
    check x ↔ Every children rule x := by
  rw [unfolding,step]
  refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun edge => ?_
  exact exact_check size smaller unfolding y
termination_by size x
decreasing_by exact smaller _ _ edge

end Tree

def ReadRoot (fn : CheckedFunction) (e : Expr) := ∃ token, e = .name token ∧ Root fn token

def EditRoot (fn : CheckedFunction) (e : Expr) := ∃ token, e = .name token ∧ ParentRoot fn token

theorem edit_name : editName fn e ↔ EditRoot fn e := by
  cases e <;> simp [EditRoot,editName,Scope.Windows.incoming_iff]

theorem edit_length : editLength fn mode e f ↔ f.text = "len" ∧ mode ≠ .readonly ∧ EditRoot fn e := by
  simp [editLength,edit_name,and_assoc]

def Record (env : TypeEnv) (t : Ty) := ∃ n, t = .named n ∧ n ∈ env.records

theorem record_iff (env : TypeEnv) (t) : env.isRecord t ↔ Record env t := by
  cases t <;> simp [TypeEnv.isRecord,Record,Std.HashMap.mem_iff_contains]

/-- A reader sees typed copies and original readonly views. In editable
    mode it can access its incoming edit formal. Extent mode allows the
    length of that formal in setup. -/
def Read (env : TypeEnv) (fn : CheckedFunction) (mode : Access) : Expr → Prop
  | .name token => ∃ t, TypedAt fn (.name token) t ∧
      (Copyable env t ∨ (IsView t ∧ Root fn token) ∨ (mode = .editable ∧ ParentRoot fn token))
  | .field base f => ∃ t, TypedAt fn base t ∧
      ((f.text = "len" ∧ mode ≠ .readonly ∧ EditRoot fn base) ∨
       (IsView t ∧ f.text = "len" ∧ ReadRoot fn base) ∨ (Record env t ∧ Copyable env t))
  | .index base .. => (mode = .editable ∧ EditRoot fn base) ∨ (∃ t, TypedAt fn base t ∧ IsView t ∧ ReadRoot fn base)
  | .window .. | .spawn .. => False
  | _ => True

/-- Operand occurrences whose evaluation needs its own read permission.
    An index or edit-length read obtains its root from the containing
    operation. The observation checker handles the operand of an await. -/
def operands (fn : CheckedFunction) (mode : Access) : Expr → Array Expr
  | .call _ args => args
  | .unary _ a | .propagate _ a | .index _ _ a => #[a]
  | .binary _ a b => #[a,b]
  | .field base f => if editLength fn mode base f then #[] else #[base]
  | .matchValue _ value arms => #[value] ++ arms.map (·.2.2.2)
  | _ => #[]

def Readable (env : TypeEnv) (fn : CheckedFunction) (mode : Access) :=
  Tree.Every (operands fn mode) (Read env fn mode)

private theorem operand_smaller (fn mode e child) (mem : child ∈ operands fn mode e) : sizeOf child < sizeOf e := by
  cases e <;> simp [operands] at mem
  case call => have sm := Array.sizeOf_lt_of_mem mem; simp; omega
  case field => rw [mem.2]; simp; omega
  case matchValue =>
    rcases mem with rfl|⟨a,b,c,hit⟩
    · simp; omega
    · have sm := Array.sizeOf_lt_of_mem hit
      simp at sm
      simp; omega
  case binary => rcases mem with rfl|rfl <;> simp <;> omega
  all_goals subst child; simp <;> omega

theorem both {a b : Except String Unit} : (a >>= fun _ => b) = .ok () ↔ a = .ok () ∧ b = .ok () := by
  cases a <;> simp [Bind.bind,Except.bind]

theorem discard_root : discard (captureRoot fn e) = .ok () ↔ ReadRoot fn e := by
  change (captureRoot fn e >>= fun _ => pure ()) = .ok () ↔ _
  simp [binds,root_iff,ReadRoot,pure,Except.pure]

private theorem unit_ok (a : Except String Unit) : (∃ x, a = .ok x) ↔ a = .ok () :=
  ⟨fun ⟨(),ok⟩ => ok,fun ok => ⟨_,ok⟩⟩

theorem required (b : Bool) (bad : String) :
    (if b then pure () else Except.error bad) = .ok () ↔ b := by cases b <;> simp [pure,Except.pure]

private theorem read_step (env fn mode e) : pureExpr env fn e mode = .ok () ↔
    Read env fn mode e ∧ ∀ a ∈ operands fn mode e, pureExpr env fn a mode = .ok () := by
  cases e <;> rw [pureExpr]
  case name =>
    simp only [binds,failAt,required]
    simp [condition,typed_iff,copyable_iff,readonly_iff,incoming_iff,Scope.Windows.incoming_iff,
      Read,operands,pure,Except.pure,failAt,or_assoc]
  case call name args =>
    simp only [both,pure,Except.pure,and_true]
    change Scope.each args (fun a => pureExpr env fn a mode) = .ok () ↔ _
    simp [Read,operands,Scope.each_iff]
  case field base f =>
    simp only [Read,←edit_length]
    by_cases h : editLength fn mode base f <;>
      simp [h,binds,condition,typed_iff,record_iff,copyable_iff,readonly_iff,unit_ok,discard_root,
        operands,pure,Except.pure,failAt]
    constructor
    · rintro ⟨t,ty,⟨⟨v,len⟩,ref,base⟩|⟨_,copy,base⟩⟩
      · exact ⟨⟨t,ty,.inl ⟨v,len,ref⟩⟩,base⟩
      · exact ⟨⟨t,ty,.inr copy⟩,base⟩
    · rintro ⟨⟨t,ty,⟨v,len,ref⟩|copy⟩,base⟩
      · exact ⟨t,ty,.inl ⟨⟨v,len⟩,ref,base⟩⟩
      · exact ⟨t,ty,.inr ⟨fun v => (copy.2.not_view v).elim,copy,base⟩⟩
  case index base s i =>
    by_cases h : mode = .editable ∧ EditRoot fn base <;>
      simp [h,binds,condition,typed_iff,readonly_iff,unit_ok,discard_root,edit_name,
        Read,operands,pure,Except.pure,failAt]
    simp only [←and_assoc,exists_and_right]
  case matchValue t value arms =>
    simp only [both,pure,Except.pure,and_true]
    change (_ ∧ Scope.each arms (fun a => pureExpr env fn a.2.2.2 mode) = .ok ()) ↔ _
    simp only [Read,operands,Scope.each_iff,Array.forall_mem_append,Array.forall_mem_map]
    simp
  all_goals simp [Read,operands,failAt,pure,Except.pure,both]

theorem pure_expr_iff (env fn mode e) : pureExpr env fn e mode = .ok () ↔ Readable env fn mode e :=
  Tree.exact_check sizeOf (operand_smaller fn mode) (read_step env fn mode) e

end ViveProofs.Scheduling.Workers
