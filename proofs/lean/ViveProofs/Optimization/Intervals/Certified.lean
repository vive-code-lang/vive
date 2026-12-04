-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Intervals.Summaries

namespace ViveProofs.Optimization.Intervals
open Vive.Core Reference
open Vive.Compiler.Optimization.Intervals

abbrev Solver := CheckedProc → Row → Option Table
def Accurate (g : Checked) (read : Solver) :=
  ∀ {q pc fs a s policy grant}, Provider.History g policy grant q a pc s → Holds fs a →
    ∃ row, atPC (read q fs) pc = some row ∧ Holds row s

structure Summary where
  child : CheckedProc
  rows : Thunk (Option Table)
  actuals : List Nat
  yes : Nat
  no : Nat

/-- Analyze a callee in the context of its particular arguments.
Window preflight and opaque replies publish no new facts. -/
def capture (g : Checked) (read : Solver) (q : CheckedProc) (pc : Nat) (fs : Thunk Row) : Option Summary :=
  match q.code[pc]? with
  | some (.step (.call name _ ids []) y n) =>
    match g.procs.find? (·.decl.name == name) with
    | some f =>
      if f.decl.nativeLeaf.isNone then some ⟨f,Thunk.mk fun _ => read f (parameters fs.get ids),ids,y,n⟩
      else none
    | none => none
  | _ => none

def effects (s : Option Summary) (dst : Nat) : Row :=
  match s with
  | none => []
  | some f => project (exits f.child f.rows.get f.yes f.no dst) f.actuals

def Offered (g : Checked) (read : Solver) (q : CheckedProc) (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  ∀ fs, Holds fs.get s → Holds (effects (capture g read q pc fs) dst) t

variable {g : Checked} {read : Solver} {q child : CheckedProc} {pc : Nat}

private theorem none_ (h : ∀ name ts ids y n, q.code[pc]? ≠ some (.step (.call name ts ids []) y n)) :
    Offered g read q pc s dst t := by
  intro fs _
  unfold capture
  split
  · rename_i name ts ids y n hit
    exact (h _ _ _ _ _ hit).elim
  · exact empty t

private theorem call (right : Accurate g read) (site : q.code[pc]? = some (.step (.call nm ts ids ws) y n))
    (prep : prepareCall s ids ws = .ok (some (xs,parents)))
    (found : g.procs.find? (·.decl.name == nm) = some child)
    (body : Provider.History g policy supply child (entrySlots child xs) ret out)
    (returns : child.code[ret]? = some (.ret ok)) :
    Offered g read q pc s (if ok then y else n) (returned s ids parents out) := by
  intro fs prev
  cases ws <;> simp only [capture,effects,site,found]
  · by_cases leaf : child.decl.nativeLeaf.isNone <;> simp [leaf]
    · exact restore q (reply (right body (invoked prev prep)) returns)
    · exact empty _
  · exact empty _

private theorem foreign (site : q.code[pc]? = some (.step (.call nm ts ids ws) y n))
    (found : g.procs.find? (·.decl.name == nm) = some child) (leaf : child.decl.nativeLeaf = some provider) :
    Offered g read q pc s dst t := by
  intro fs _
  cases ws <;> simp [capture,effects,site,found,leaf,empty]

abbrev Hop (g : Checked) (plan : Thunk CallFrame.Plan) (read : Solver) (policy : RunPolicy) (q : CheckedProc)
    (pc : Nat) (s : Slots) (dst : Nat) (t : Slots) :=
  CallFrame.Step plan.get q policy pc s dst t ∧ Offered g read q pc s dst t

theorem visit {plan : Thunk CallFrame.Plan} (h : CallFrame.validates g plan.get) (reader : Accurate g read)
    (ran : Provider.History g policy grant q start pc s) : Vive.Analysis.Visit (Hop g plan read policy q) start pc s := by
  induction ran with
  | entry => exact .entry
  | jump _ site prev => exact prev.next ⟨.jump site,none_ (by simp [site])⟩
  | op _ site raw prev =>
    refine prev.next ⟨.op site raw,none_ ?_⟩
    intro name ts ids i j h
    cases Option.some.inj (site.symm.trans h)
    contradiction
  | denied _ site eligible prev =>
    have may := Provider.mayDeny eligible
    exact prev.next ⟨.denied site may,none_ (by cases may <;> simp [site])⟩
  | scheduled _ site seen prev =>
    exact prev.next ⟨.scheduled site seen,none_ (by cases seen <;> simp [site])⟩
  | windowRefused _ site _ prev =>
    exact prev.next ⟨.call site false (fun _ _ => rfl),none_ (by simp [site])⟩
  | call _ site prep found body exits prev _ =>
    exact prev.next ⟨.call site _ (CallFrame.returned_frame h prep found (CallFrame.suppliedVisit h body) exits),
      call reader site prep found body exits⟩
  | native _ site _ found leaf _ prev =>
    exact prev.next ⟨.call site _ (CallFrame.native_frame h found leaf),foreign site found leaf⟩

end ViveProofs.Optimization.Intervals
