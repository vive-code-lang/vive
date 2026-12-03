-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Words
import Vive.Compiler.Optimization.Flow

/-! An equality at a local instruction may originate from a successful
comparison, a folded value or a preserved actual parameter. Validate the
join and every possible incoming edge before using those equalities. -/

namespace Vive.Compiler.Optimization.WordFlow
open Core Reference Correspondence.Frame
open Flow (survives keeps scheduled)
open Analysis.WordFacts (foldCmp)

private def equate (facts : Homes.Facts) (a b : Arg) :=
  if a = b then facts else
  match a,b with
  | .reg i,k | k,.reg i => Homes.remember facts i k
  | _,_ => facts

private theorem meaning (h : readArg s arg = .ok w) : Homes.meaning s arg = .ok (.word w) := by
  cases arg with
  | lit => cases h; rfl
  | reg i =>
    obtain ⟨v,read,tag⟩ := Result.bind_ok h
    cases v <;> cases tag
    exact read

private theorem equated (valid : Homes.Holds kept s) (eq : Homes.meaning s a = Homes.meaning s b) :
    Homes.Holds (equate kept a b) s := by
  unfold equate
  split <;> try exact valid
  split <;> first | exact valid | exact Homes.remembered valid eq | exact Homes.remembered valid eq.symm

private def remember (size : Nat) (op : Op) (ok : Bool) (saved : Homes.Facts) :=
  match op with
  | .cmp .eq a b => if ok then equate saved a b else saved
  | .divmod q r (.lit n) (.lit d) =>
    if ok && q < size && r < size && q != r then
      Homes.remember (Homes.remember saved q (.lit (n / d))) r (.lit (n % d))
    else saved
  | _ => Homes.record size op saved

private theorem remembered (raw : runOp policy s m op = .ok out) (held : Homes.Holds saved out.slots) :
    Homes.Holds (remember s.size op out.ok saved) out.slots := by
  unfold remember
  split
  · rename_i a b
    obtain ⟨u,x,h⟩ := Result.bind_ok raw
    obtain ⟨v,y,hit⟩ := Result.bind_ok h
    cases hit
    split <;> try exact held
    rename_i ok
    have eq : u = v := by simpa [Vive.Core.IR.Cmp.eval] using ok
    exact equated held ((meaning x).trans (eq ▸ (meaning y).symm))
  · rename_i q r n d
    simp only [runOp, readArg, pure, Except.pure, bind, Except.bind] at raw
    split at raw <;> cases raw
    · exact held
    · split <;> try exact held
      rename_i valid
      simp only [Bool.and_eq_true,decide_eq_true_eq,true_and,bne_iff_ne] at valid
      apply Homes.remembered
      · apply Homes.remembered held
        simp only [liveAt_set_other valid.2.symm,liveAt_set_self valid.1.1,Homes.meaning]
      · exact liveAt_set_self (by simpa [Array.set!_eq_setIfInBounds] using valid.1.2) _
  · exact Homes.recorded held raw

/-- Exclude an edge only when every possible transition has the other
outcome. Scheduled protocol actions can depart by either edge. -/
private def outcome (op : Op) : Option Bool :=
  match op with
  | .cmp fn a b => foldCmp fn a b
  | .protocol .. | .bank .. | .choice | .joinStart => none
  | _ => if op.canTakeFailure then none else some true

private theorem possible (raw : runOp policy s mem op = .ok out) (take : outcome op = some ok) : out.ok = ok := by
  unfold outcome at take
  split at take <;> try contradiction
  · obtain ⟨u,x,next⟩ := Result.bind_ok raw
    obtain ⟨v,y,hit⟩ := Result.bind_ok next
    cases hit
    exact compare x y take
  · split at take <;> try contradiction
    cases take
    exact (runOp_outcome raw).resolve_right (by assumption)

private def outgoing (plan : Thunk CallFrame.Plan) (size : Nat) (facts : Homes.Facts) (op : Op) (y n : Nat) :=
  let folded := reduce (substitute (Homes.original facts) op)
  let edge (ok : Bool) := (if ok then y else n,remember size folded ok (Homes.filter (survives plan op ok) facts))
  match outcome folded with
  | some ok => [edge ok]
  | none => [edge true,edge false]

def advance (plan : Thunk CallFrame.Plan) (q : CheckedProc) (pc : Nat) (facts : Homes.Facts) : List (Nat × Homes.Facts) :=
  match q.code[pc]? with
  | some (.jump j) => [(j,facts)]
  | some (.step op y n) => outgoing plan q.decl.slots.length facts op y n
  | _ => []

private theorem transition (valid : Flow.Valid Homes.Holds q facts s) (edge : CallFrame.SizedStep plan.get q policy pc s j t) :
    ∃ f, (j,f) ∈ advance plan q pc facts ∧ Flow.Valid Homes.Holds q f t := by
  have arity := edge.2.trans valid.1
  cases edge.1 with
  | jump site => exact ⟨facts,by simp [advance,site],valid⟩
  | @op _ m op out y n site raw =>
    have reduced := reduce_raw ((substituted valid.2).trans raw)
    refine ⟨_,?_,arity,remembered reduced (Homes.kept valid.2 (fun _ survived => keeps (plan := plan) raw survived))⟩
    simp only [advance,site,outgoing,←valid.1]
    cases h : outcome (reduce (substitute (Homes.original facts) op)) with
    | none => cases out.ok <;> simp
    | some ok =>
      have e := possible reduced h
      subst ok
      exact List.mem_cons_self
  | @denied op _ _ y site may =>
    refine ⟨Homes.filter (survives plan op false) facts,?_,arity,Homes.kept valid.2 (fun _ _ => rfl)⟩
    simp only [advance,site]
    cases may <;> exact List.mem_cons_of_mem _ List.mem_cons_self
  | @scheduled op _ ok _ y n site obs =>
    refine ⟨_,?_,arity,Homes.kept valid.2 (fun _ survived => scheduled (plan := plan) obs survived)⟩
    simp only [advance,site]
    cases obs <;> first
      | exact List.mem_cons_self
      | exact List.mem_cons_of_mem _ List.mem_cons_self
      | cases ok <;> first | exact List.mem_cons_self | exact List.mem_cons_of_mem _ List.mem_cons_self
  | @call name ts args ws _ _ y n site ok same =>
    refine ⟨Homes.filter (survives plan (.call name ts args ws) ok) facts,?_,arity,Homes.kept valid.2 same⟩
    simp only [advance,site]
    cases ok
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self

def infer (plan : Thunk CallFrame.Plan) (q : CheckedProc) (seed : Homes.Facts := []) :=
  Analysis.forward q.code.size seed Homes.intersect (advance plan q)

def aliases (plan : Thunk CallFrame.Plan) (q : CheckedProc) (seed : Homes.Facts) (pc : Nat) :=
  Flow.row (infer plan q seed) pc

theorem knowledge (checked : CallFrame.validates p plan.get) (path : Provider.History p policy supplied q start pc slots)
    (arity : start.size = q.decl.slots.length) (initial : Homes.Holds seed start) :
    Homes.Holds (aliases plan q seed pc) slots :=
  Flow.knowledge (fun _ => by simp [Homes.Holds]) Homes.intersected transition checked path arity initial

end Vive.Compiler.Optimization.WordFlow
