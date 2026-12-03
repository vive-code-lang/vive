-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.LoanValues
import Vive.Compiler.Optimization.Flow

namespace Vive.Compiler.Optimization.Loans
open Core Reference Borrows

local instance : BEq Location := instBEqOfDecidableEq

private def keep (preserves : Nat → Bool) (fs : Facts) :=
  fs.filter fun (i,loc) => preserves i && preserves loc.base

private theorem kept (ok : Holds fs s) (test : ∀ i, retains i = true → t[i]? = s[i]?) : Holds (keep retains fs) t := by
  rintro ⟨i,loc⟩ member
  obtain ⟨prior,both⟩ := List.mem_filter.mp member
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp both
  simpa only [Snapshot,value,liveAt,readPlace,readRoot,test _ x,test _ y] using ok (i,loc) prior

private def remember (before saved : Facts) (size : Nat) (op : Op) :=
  match op with
  | .borrow d i path =>
    let loc := resolve before i path
    if d < size && d != loc.base then (d,loc)::saved else saved
  | _ => saved

private theorem remembered (prior : Holds fs s) (raw : runOp policy s mem op = .ok out) (kept : Holds saved out.slots) :
    Holds (remember fs saved s.size op) out.slots := by
  unfold remember
  split <;> try exact kept
  rename_i d i path
  dsimp only
  split <;> try exact kept
  rename_i target
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at target
  obtain ⟨v,read,hit⟩ := Result.bind_ok raw
  cases hit
  have found := (resolved prior).trans read
  refine List.forall_mem_cons.mpr ⟨⟨v,liveAt_set_self target.1 _,?_⟩,kept⟩
  simpa only [value,readPlace,readRoot,liveAt_set_other target.2] using found

private def advance (plan : Thunk CallFrame.Plan) (q : CheckedProc) (pc : Nat) (fs : Facts) : List (Nat × Facts) :=
  match q.code[pc]? with
  | some (.jump j) => [(j,fs)]
  | some (.step op y n) =>
    let edge (ok : Bool) := remember fs (keep (Flow.survives plan op ok) fs) q.decl.slots.length op
    [(y,edge true),(n,edge false)]
  | _ => []

private theorem transition (valid : Flow.Valid Holds q fs s) (edge : CallFrame.SizedStep plan.get q policy pc s j t) :
    ∃ f, (j,f) ∈ advance plan q pc fs ∧ Flow.Valid Holds q f t := by
  have arity := edge.2.trans valid.1
  cases edge.1 with
  | jump site => exact ⟨fs,by simp [advance,site],valid⟩
  | @op _ m op out y n site raw =>
    refine ⟨_,?_,arity,remembered valid.2 raw (kept valid.2 (fun _ h => Flow.keeps (plan := plan) raw h))⟩
    simp only [advance,site,←valid.1]
    cases out.ok <;> simp
  | @denied op _ _ y site may =>
    refine ⟨keep (Flow.survives plan op false) fs,?_,arity,kept valid.2 (fun _ _ => rfl)⟩
    simp only [advance,site]
    cases may <;> exact List.mem_cons_of_mem _ List.mem_cons_self
  | @scheduled op _ ok _ y n site obs =>
    refine ⟨_,?_,arity,kept valid.2 (fun _ h => Flow.scheduled (plan := plan) obs h)⟩
    have same (saved : Facts) : remember fs saved q.decl.slots.length op = saved := by cases obs <;> rfl
    cases ok <;> simp only [advance,site,same] <;> simp
  | @call name ts args ws _ _ y n site ok same =>
    refine ⟨keep (Flow.survives plan (.call name ts args ws) ok) fs,?_,arity,kept valid.2 same⟩
    cases ok <;> simp [advance,site,remember]

private def meet (a b : Facts) := a.filter b.contains

private theorem joined (eq : meet old out == old) (h : Holds out s) : Holds old s := by
  rw [←beq_iff_eq.mp eq]
  intro pair mem
  exact h pair (List.contains_iff_mem.mp (List.mem_filter.mp mem).2)

def infer (plan : Thunk CallFrame.Plan) (q : CheckedProc) :=
  Analysis.forward q.code.size [] meet (advance plan q)

def aliases (plan : Thunk CallFrame.Plan) (q : CheckedProc) (pc : Nat) :=
  Flow.row (infer plan q) pc

theorem knowledge (checked : CallFrame.validates p plan.get) (path : Provider.History p policy supplied q start pc slots)
    (arity : start.size = q.decl.slots.length) : Holds (aliases plan q pc) slots :=
  Flow.knowledge (fun _ => by simp [Holds]) joined transition checked path arity (by simp [Holds])

end Vive.Compiler.Optimization.Loans
