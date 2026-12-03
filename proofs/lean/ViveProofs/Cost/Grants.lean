-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities.Principal
import ViveProofs.Cost.Worklist

/-! Exact grant checking processes a PC once and compares each
    arriving grant. A first visit can send up to five successors at
    a parallel dispatch. Charge each possible successor once to its
    source PC, including the edge that leads to a failing arrival. -/
namespace ViveProofs.Cost.Grants

open Vive.Core Capabilities
open Vive.Analysis.Worklist (Run Front)

def degree : Instr → Nat
  | .ret .. | .fault => 0
  | .jump _ => 1
  | .step (.protocol _) .. => 2
  | .step (.call _ _ _ ws) .. => if ws.isEmpty then 2 else 3
  | .step .joinStart .. => 5
  | .step op .. => if op.canTakeFailure then 2 else 1

theorem degree_le (i : Instr) : degree i ≤ 5 := by
  unfold degree
  split <;> first | omega | split <;> omega

private theorem mapped {f : α → Result β} {xs : List α} (ok : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,next,ok⟩ := Result.bind_ok ok
    cases Except.ok.inj ok
    simpa using ih next

theorem degree_bound (done : expand p faulty q pc g ins = .ok edges) : edges.length ≤ degree ins := by
  unfold expand at done
  split at done
  · rename_i ok
    cases e : Vive.Standard.rules.fits g (if ok then q.decl.capabilities.yes else q.decl.capabilities.no).model <;>
      simp only [e,Bool.false_eq_true,↓reduceIte] at done <;> try contradiction
    cases Except.ok.inj done; simp [degree]
  · obtain ⟨_,_,ok⟩ := Result.bind_ok done
    cases Except.ok.inj ok; simp [degree]
  · cases Except.ok.inj done; simp [degree]
  · split at done <;> try contradiction
    rename_i a b _
    cases Except.ok.inj done
    cases a <;> cases b <;> simp [degree]
  · rename_i name ts args ws y n
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok done
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    cases e : faulty.contains name <;> simp only [e,Bool.false_eq_true,↓reduceIte] at done
    all_goals
      obtain ⟨_,_,done⟩ := Result.bind_ok done
      obtain ⟨_,_,done⟩ := Result.bind_ok done
      obtain ⟨_,_,done⟩ := Result.bind_ok done
      cases Except.ok.inj done
      simp only [degree,List.length_append]
      split <;> simp
  · obtain ⟨_,_,done⟩ := Result.bind_ok done
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok done
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    obtain ⟨_,_,done⟩ := Result.bind_ok done
    obtain ⟨ys,all,done⟩ := Result.bind_ok done
    have len : ys.length = 4 := mapped all
    cases Except.ok.inj done
    simp only [degree,List.length_append,len]
    split <;> simp
  · cases Except.ok.inj done
    simp_all [degree]
    split <;> simp

def credit (cost : Nat → Nat) (seen : Table) (i : Nat) := if seen[i]? = none then cost i else 0

def reserve (q : CheckedProc) (cost : Nat → Nat) (seen : Table) := Worklist.total q.code.size (credit cost seen)

theorem consumed (emits : Emitted p names q seen x es) (cost) :
    reserve q cost (seen.insert x.1 x.2) + credit cost seen x.1 = reserve q cost seen := by
  let newer := seen.insert x.1 x.2
  have same (i) (other : i ≠ x.1) : credit cost newer i = credit cost seen i := by
    simp [credit,newer,Std.HashMap.getElem?_insert,Ne.symm other]
  have zero : credit cost newer x.1 = 0 := by simp [credit,newer]
  rcases emits with ⟨prev,_⟩ | ⟨_,sent⟩
  · have old : credit cost seen x.1 = 0 := by simp [credit,prev]
    rw [old,Nat.add_zero]
    apply Worklist.total_congr
    intro i _
    by_cases eq : i = x.1
    · subst i; exact zero.trans old.symm
    · exact same i eq
  have taken := Worklist.total_cell (expanded_pc sent) (fun i _ => same i)
  rw [zero,Nat.add_zero] at taken
  exact taken

def price (q : CheckedProc) (consumed pc : Nat) := degree q.code[pc]! - consumed
def budget (q : CheckedProc) (k : Nat) := Worklist.total q.code.size (price q k)

private theorem advance (k : Nat) (h : visit p names q x rest seen = .ok (todo,next)) :
    todo.length + reserve q (price q k) next ≤ rest.length + reserve q (price q k) seen + k := by
  obtain ⟨es,sent,rfl,rfl⟩ := visit_iff.mp h
  have cost := consumed sent (price q k)
  rw [List.length_append]
  rcases sent with ⟨_,rfl⟩ | ⟨fresh,ok⟩
  · simp only [List.length_nil,Nat.zero_add]; omega
  have count := degree_bound ok
  simp only [credit,fresh,↓reduceIte,price] at cost
  omega

def pending (cap : Nat) (trace_ : List (Front Claim Table)) := ∀ f ∈ trace_, f.rest.length + 1 ≤ cap

/-- The residual work budget strictly decreases, even if the source
    graph contains a cycle. The queue bound subtracts the popped head
    before charging new arrivals. -/
theorem finite (p : Checked) (names : List String) (q : CheckedProc) (todo : List Claim) (seen : Table) :
    ∃ hist out, Run (visit p names q) todo seen hist out ∧
      hist.length ≤ todo.length + reserve q (price q 0) seen ∧
      pending (todo.length + reserve q (price q 1) seen) hist := by
  cases todo with
  | nil => exact ⟨_,_,.empty,by simp,by simp [pending]⟩
  | cons x rest =>
    cases h : visit p names q x rest seen with
    | error why => exact ⟨_,_,.failed h,by simp; omega,by simp [pending]⟩
    | ok pair =>
      rcases pair with ⟨next,s⟩
      have shrink := advance 0 h
      have stay := advance 1 h
      obtain ⟨hist,out,run,bound,peak⟩ := finite p names q next s
      refine ⟨_,_,.step h run,?_,?_⟩
      · simp only [List.length_cons]; omega
      intro f m
      rcases List.mem_cons.mp m with rfl | later
      · simp
      have := peak f later
      simp only [List.length_cons]
      omega
termination_by todo.length + reserve q (price q 0) seen
decreasing_by simp_wf; omega

private theorem blank : reserve q cost {} = Worklist.total q.code.size cost := by
  apply Worklist.total_congr
  intro i _
  simp [credit]

def allocation (q : CheckedProc) (seen : Table) := seen.size + reserve q (fun _ => 1) seen

private theorem balance (sent : Emitted p faulty q seen x es) :
    allocation q (seen.insert x.1 x.2) = allocation q seen := by
  have change_ := consumed sent (fun _ => 1)
  unfold allocation
  rw [Std.HashMap.size_insert]
  have live : x.1 ∈ seen ↔ seen[x.1]?.isSome := by rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?]
  cases hit : seen[x.1]? <;> simp [credit,live,hit] at change_ ⊢ <;> omega

private theorem conserved (run : Run (visit p names q) todo seen hist result) :
    (∀ f ∈ hist, allocation q f.state = allocation q seen) ∧
    (∀ out, result = .ok out → allocation q out = allocation q seen) := by
  induction run with
  | empty => simp
  | failed => simp
  | step ok _ ih =>
    obtain ⟨_,sent,_,rfl⟩ := visit_iff.mp ok
    rw [balance sent] at ih
    exact ⟨List.forall_mem_cons.mpr ⟨rfl,ih.1⟩,ih.2⟩

def tables (size : Nat) (hist : List (Front Claim Table)) (result : Result Table) :=
  (∀ f ∈ hist, f.state.size ≤ size) ∧ (∀ out, result = .ok out → out.size ≤ size)

theorem storage (run : Run (visit p names q) todo {} hist result) : tables q.code.size hist result := by
  have all := conserved run
  have empty : allocation q {} = q.code.size := by simp [allocation,blank]
  rw [empty] at all
  have le (seen) (e : allocation q seen = q.code.size) : seen.size ≤ q.code.size := by
    unfold allocation at e
    omega
  exact ⟨fun f m => le _ (all.1 f m),fun x h => le x (all.2 x h)⟩

def Allowed (q : CheckedProc) := q.decl.nativeLeaf.isSome → !q.decl.capabilities.used

def Measured (p : Checked) (names : List String) (q : CheckedProc) (visits peak : Nat) :=
  ∃ hist, Run (visit p names q) (entry q) {} hist (states p names q) ∧
    hist.length ≤ visits ∧ pending peak hist ∧ tables q.code.size hist (states p names q)

/-- The initial rejection of a foreign worker carrying grants is
    followed by zero visits. Every other result, including a rejection
    during the walk, has a finite, bounded visit history. -/
theorem reading (allow : Allowed q) :
    Measured p names q ((entry q).length + budget q 0) ((entry q).length + budget q 1) := by
  obtain ⟨hist,result,run,count,peak⟩ := finite p names q (entry q) {}
  have old : ¬(q.decl.nativeLeaf.isSome && q.decl.capabilities.used) := by
    intro h
    obtain ⟨leaf,yes⟩ := Bool.and_eq_true_iff.mp h
    have := allow leaf
    simp [yes] at this
  have final_ : states p names q = result := by simp [states,old,run.result]
  rw [blank] at count peak
  unfold Measured
  rw [final_]
  exact ⟨hist,run,count,peak,storage run⟩

theorem max_budget (q : CheckedProc) (k : Nat) : budget q k ≤ q.code.size * (5-k) := by
  rw [←Worklist.total_const]
  exact Worklist.total_le (fun i _ => Nat.sub_le_sub_right (degree_le q.code[i]!) k)

theorem linear (allow : Allowed q) : Measured p names q (1+q.code.size*5) (1+q.code.size*4) := by
  obtain ⟨hist,run,bound,peak,space⟩ := reading (p := p) (names := names) allow
  have initial : (entry q).length ≤ 1 := by unfold entry; split <;> simp
  have steps := max_budget q 0
  have grows := max_budget q 1
  refine ⟨hist,run,by omega,?_,space⟩
  intro f m
  have := peak f m
  omega

/-- A declarative solution rules out failure on every item in the
    finite worklist. The resulting table is a subassignment of it. -/
theorem complete (spec : Typing.Protocols p q ideal (.ofList names)) :
    ∃ held, states p names q = .ok held ∧ Partial held ideal := by
  obtain ⟨_,run,_⟩ := reading (p := p) (names := names) spec.1
  exact feasible spec run

theorem accepted_iff : (∃ held, states p names q = .ok held) ↔ ∃ ideal, Typing.Protocols p q ideal (.ofList names) := by
  constructor
  · rintro ⟨held,done⟩
    exact ⟨held,states_protocols done⟩
  rintro ⟨ideal,valid⟩
  obtain ⟨held,run,_⟩ := complete valid
  exact ⟨held,run⟩

theorem decidable_check : (∃ held, states p names q = .ok held) ↔
    Typing.Protocols p q (Typing.Authority.infer p q (.ofList names)).val (.ofList names) :=
  accepted_iff.trans Typing.Authority.infer_iff.symm

end ViveProofs.Cost.Grants
