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

def permits (formals : List Formal) (slot : Nat) : Instr → Bool
  | .step (.bank ..) .. | .step (.protocol ..) .. => false
  | other => ScalarInputs.permitsWith primitiveKeeps formals slot other

def valid (g : Checked) (formals : List Formal) (key : Formal) :=
  (g.findProc? key.1).any fun proc => proc.decl.nativeLeaf.isNone && proc.code.all (permits formals key.2)

abbrev Closed (g : Checked) (fs : List Formal) := fs.all (valid g fs)

theorem rule {pc : Nat} {q : CheckedProc} (ok : q.code.all (permits fs i) = true) (site : q.code[pc]? = some ins) : permits fs i ins := by
  obtain ⟨bound,hit⟩ := Array.getElem?_eq_some_iff.mp site
  simpa [hit] using Array.all_eq_true.mp ok pc bound

theorem primitive (ok : permits fs i (.step op y n)) (ran : runOp policy s m op = .ok out) : out.slots[i]? = s[i]? := by
  apply ScalarInputs.primitive_keeps ran
  cases op <;> first | exact ok | contradiction

theorem scheduled (ok : permits fs i (.step op y n)) (ran : Provider.Observed d op s tag out) : out[i]? = s[i]? := by
  cases ran <;> first | rfl | contradiction

theorem target (ok : permits fs i (.step (.call name ts args ws) y n)) (closed : Closed g fs)
    (arg : (i,j) ∈ args.zipIdx) :
    ∃ q, g.findProc? name = some q ∧ q.decl.nativeLeaf = none ∧ q.code.all (permits fs j) = true ∧ ws.any (·.position == j) = false := by
  have both : fs.contains (name,j) = true ∧ ws.any (·.position == j) = false := by
    simpa using List.all_eq_true.mp ok _ arg
  have held := List.all_eq_true.mp closed _ (List.contains_iff_mem.mp both.1)
  unfold valid at held
  cases hit : g.findProc? name with
  | none => simp only [hit,Option.any_none,Bool.false_eq_true] at held
  | some q =>
    simp only [hit,Option.any_some,Bool.and_eq_true,Option.isNone_iff_eq_none] at held
    exact ⟨q,rfl,held.1,held.2,both.2⟩

theorem unchanged (closed : Closed g fs) (path : Provider.History g policy supply q initial pc slots) :
    ∀ i, q.code.all (permits fs i) = true → slots[i]? = initial[i]? := by
  induction path with
  | entry => intro _ _; rfl
  | jump _ _ prior | denied _ _ _ prior | windowRefused _ _ _ prior => exact prior
  | op _ site ran ih => exact fun i all => (primitive (rule all site) ran).trans (ih i all)
  | scheduled _ site ran ih => exact fun i all => (scheduled (rule all site) ran).trans (ih i all)
  | @call proc start pc s name types args windows yes no values parents callee ret returned ok
      _ site prep found _ _ ih child =>
    intro i all
    refine Eq.trans ?_ (ih i all)
    apply ScalarInputs.restore_plain (callee:=callee) prep
    intro j arg
    obtain ⟨_,look,_,kept,plain⟩ := target (rule all site) closed arg
    rw [Checked.findProc?_eq,found] at look
    cases Option.some.inj look
    exact ⟨plain,child _ kept⟩
  | native _ site prep found leaf _ ih =>
    intro i all
    refine Eq.trans ?_ (ih i all)
    apply Range.call_other
    intro supplied
    obtain ⟨j,mem⟩ := List.mem_iff_getElem?.mp supplied
    obtain ⟨_,look,plain,_⟩ := target (rule all site) closed (List.mem_zipIdx_iff_getElem?.mpr mem)
    rw [Checked.findProc?_eq,found] at look
    cases Option.some.inj look
    rw [leaf] at plain
    cases plain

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
