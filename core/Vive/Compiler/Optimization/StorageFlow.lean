-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Flow

/-! A snapshot depends on selected slots. Keep it when those slots
survive the edge, learn a new snapshot from the primitive's result,
and intersect the snapshots reaching a join. Loans and tags use
separate tables so an idle analysis stays lazy. -/

namespace Vive.Compiler.Optimization.Flow
open Core Reference

private def other (op : Op) := Provider.canRefuse op || (op matches .call .. | .protocol .. | .choice | .bank ..)

def Holds (meaning : α → Slots → Prop) (fs : List α) (s : Slots) := ∀ x ∈ fs, meaning x s

/-- The local proof obligations for a table of observations. -/
structure Tracker (α : Type) where
  meaning : α → Slots → Prop
  keep : (Nat → Bool) → α → Bool
  same : ∀ {f : Nat → Bool} {x s t}, keep f x → (∀ i, f i → t[i]? = s[i]?) → meaning x s → meaning x t
  capture : Nat → List α → Op → Bool → List α
  captured : ∀ {policy s m op out fs x}, runOp policy s m op = .ok out → Holds meaning fs s →
    x ∈ capture s.size fs op out.ok → meaning x out.slots
  passive : ∀ {size fs op ok}, other op → capture size fs op ok = []

namespace Tracker
variable (tracker : Tracker α)

private def update (plan : Thunk CallFrame.Plan) (size : Nat) (fs : List α) (op : Op) (ok : Bool) :=
  let kept := fs.filter (tracker.keep (survives plan op ok))
  tracker.capture size fs op ok ++ kept

private theorem updated (known : Holds tracker.meaning fs s) (same : ∀ i, survives plan op ok i → t[i]? = s[i]?)
    (added : ∀ x ∈ tracker.capture size fs op ok, tracker.meaning x t) :
    Holds tracker.meaning (tracker.update plan size fs op ok) t := by
  intro x mem
  rcases List.mem_append.mp mem with took|retained
  · exact added _ took
  · obtain ⟨was,ok⟩ := List.mem_filter.mp retained
    exact tracker.same ok same (known _ was)

private def advance (plan : Thunk CallFrame.Plan) (code : Array Instr)
    (width pc : Nat) (fs : List α) : List (Nat × List α) :=
  match code[pc]? with
  | some (.jump j) => [(j,fs)]
  | some (.step op y n) =>
    let edge := tracker.update plan width fs op
    [(y,edge true),(n,edge false)]
  | _ => []

private theorem member {code : Array Instr} (site : code[pc]? = some (.step op y n)) (ok : Bool) :
    ((if ok then y else n),tracker.update plan width fs op ok) ∈ tracker.advance plan code width pc fs := by
  cases ok <;> simp [advance,site]

private theorem transition (valid : Valid (Holds tracker.meaning) q fs s) (edge : CallFrame.SizedStep plan.get q policy pc s j t) :
    ∃ f, (j,f) ∈ tracker.advance plan q.code q.decl.slotCount pc fs ∧ Valid (Holds tracker.meaning) q f t := by
  have arity := edge.2.trans valid.1
  have passive {op : Op} {ok y n} (site : q.code[pc]? = some (.step op y n)) (outside : other op)
      (go : j = if ok then y else n) (same : ∀ i, survives plan op ok i → t[i]? = s[i]?) :
      ∃ f, (j,f) ∈ tracker.advance plan q.code q.decl.slotCount pc fs ∧ Valid (Holds tracker.meaning) q f t :=
    ⟨_,go ▸ tracker.member site ok,arity,tracker.updated valid.2 same (by simp [tracker.passive outside])⟩
  cases edge.1 with
  | jump site => exact ⟨fs,by simp [advance,site],valid⟩
  | @op _ m op out y n site raw =>
    refine ⟨_,tracker.member site out.ok,arity,tracker.updated valid.2 (fun _ h => keeps raw h) ?_⟩
    rw [←Proc.slots_length,←valid.1]
    exact fun _ captured => tracker.captured raw valid.2 captured
  | denied site may => exact passive site (by cases may <;> rfl) (ok := false) rfl (fun _ _ => rfl)
  | scheduled site obs => exact passive site (by cases obs <;> rfl) rfl (fun _ h => scheduled obs h)
  | call site ok same => exact passive site (by rfl) rfl same

variable [BEq α] [LawfulBEq α]

private def meet (a b : List α) := a.filter b.contains

private theorem joined (eq : meet old out == old) (h : Holds tracker.meaning out s) : Holds tracker.meaning old s := by
  rw [←beq_iff_eq.mp eq]
  intro x mem
  exact h x (List.contains_iff_mem.mp (List.mem_filter.mp mem).2)

def inferWith (plan : Thunk CallFrame.Plan) (q : CheckedProc) (seed : List α) (join : List α → List α → List α) :=
  Analysis.forward q.code.size seed join (tracker.advance plan q.code q.decl.slotCount)

theorem onVisitWith (path : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) (init : Holds tracker.meaning seed start)
    (merge : ∀ {old out s}, join old out == old → Holds tracker.meaning out s → Holds tracker.meaning old s) :
    Holds tracker.meaning (row (tracker.inferWith plan q seed join) pc) slots :=
  (Flow.onVisit (fun _ => by simp [Holds]) merge (fun _ h step => tracker.transition h step) path arity init).2

def infer (plan : Thunk CallFrame.Plan) (q : CheckedProc) := tracker.inferWith plan q [] meet

theorem onVisit (path : Analysis.Visit (CallFrame.SizedStep plan.get q policy) start pc slots)
    (arity : start.size = q.decl.slots.length) : Holds tracker.meaning (row (tracker.infer plan q) pc) slots :=
  tracker.onVisitWith path arity (by simp [Holds]) tracker.joined

theorem knowledge (checked : CallFrame.validates p plan.get) (path : Provider.History p policy supplied q start pc slots)
    (arity : start.size = q.decl.slots.length) : Holds tracker.meaning (row (tracker.infer plan q) pc) slots :=
  tracker.onVisit (CallFrame.suppliedSizedVisit checked path) arity

end Tracker
end Vive.Compiler.Optimization.Flow
