-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Observations
import Vive.Core.ScalarForwarding

/-! Prove preservation for a closed set of forwarded formals.
    The compiler's forwarding plan supplies candidate positions.
    Every ordinary body and every use of a requested slot is checked. -/
namespace Vive.Compiler.Correspondence.Framed.EditCall.Literals
open Core Reference
open ScalarInputs (Formal primitiveKeeps)
open Frame.Order (Performs)

abbrev permits (formals : List Formal) := ScalarInputs.permitsWith primitiveKeeps formals.contains

def valid (g : Checked) (formals : List Formal) (key : Formal) :=
  (g.findProc? key.1).any fun proc => proc.decl.nativeLeaf.isNone && proc.code.all (permits formals key.2)

abbrev Closed (g : Checked) (fs : List Formal) := fs.all (valid g fs)

theorem primitive (ok : permits fs i (.step op y n)) (ran : runOp policy s m op = .ok out) : out.slots[i]? = s[i]? := by
  apply ScalarInputs.primitive_keeps ran
  cases op <;> first | exact ok | contradiction

theorem scheduled (ok : permits fs i (.step op y n)) (ran : Provider.Observed d op s tag out) : out[i]? = s[i]? := by
  exact ScalarInputs.scheduled_keeps ran (by cases ran <;> first | exact ok | contradiction)

theorem target (ok : permits fs i (.step (.call name ts args ws) y n)) (closed : Closed g fs)
    (arg : (i,j) ∈ args.zipIdx) :
    ∃ q, g.findProc? name = some q ∧ q.decl.nativeLeaf = none ∧ q.code.all (permits fs j) = true ∧ ws.any (·.position == j) = false := by
  obtain ⟨member,plain⟩ := ScalarInputs.forwarded ok arg
  have held := List.all_eq_true.mp closed _ member
  cases hit : g.findProc? name with
  | none => simp only [valid,hit,Option.any_none,Bool.false_eq_true] at held
  | some q =>
    simp only [valid,hit,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none] at held
    exact ⟨q,rfl,held.1,held.2,plain⟩

private theorem formal {q : CheckedProc} (row : q.code.all (permits fs i)) :
    q.code.all (ScalarInputs.permits q.decl fs i) := by
  apply Array.all_eq_true'.mpr
  intro site member
  have ok := Array.all_eq_true'.mp row site member
  cases site <;> try exact ok
  rename_i op _ _
  cases op <;> first | exact ok | contradiction

theorem unchanged (closed : Closed g fs) (path : Provider.History g policy supply q initial pc slots) :
    ∀ i, q.code.all (permits fs i) = true → slots[i]? = initial[i]? := by
  have local_ {name i proc} (mem : (name,i) ∈ fs) (hit : g.procs.find? (·.decl.name == name) = some proc) :
      proc.decl.nativeLeaf = none ∧ proc.code.all (permits fs i) := by
    simpa [valid,Checked.findProc?_eq,hit] using List.all_eq_true.mp closed (name,i) mem
  intro i row
  apply ScalarInputs.forwarded_slot (fun mem hit => formal (local_ mem hit).2) ?_ path i (formal row)
  intro _ _ _ _ _ _ _ mem hit leaf
  rw [(local_ mem hit).1] at leaf
  cases leaf

theorem kept (closed : Closed g fs) (ok : permits fs i (.step op y n)) (effect : Performs g dec policy s op e tag out) :
    out[i]? = s[i]? := by
  cases effect with
  | primitive ran => exact primitive ok ran
  | denied _ | declined _ => rfl
  | scheduled ran => exact scheduled ok ran
  | @returned name ts args ws ok_ ret reply =>
    by_cases mem : i ∈ args
    · obtain ⟨j,arg⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨q,hit,local_,_⟩ := target ok closed (List.mem_zipIdx_iff_getElem?.mpr arg)
      obtain ⟨_,_,_,_,_,prep,hist,_,rfl⟩ := reply.worker hit local_
      apply ScalarInputs.restore_plain (callee:=q) prep
      intro j arg
      obtain ⟨_,other,_,fixed,plain⟩ := target ok closed arg
      cases Option.some.inj (other.symm.trans hit)
      exact ⟨plain,unchanged closed hist _ fixed⟩
    · exact Range.call_other _ _ _ _ mem

end Vive.Compiler.Correspondence.Framed.EditCall.Literals
