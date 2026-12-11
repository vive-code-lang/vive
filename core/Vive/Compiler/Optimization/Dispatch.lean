-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Arguments
import Vive.Core.Optimize.Calls.Facts
import Vive.Compiler.Optimization.Transport

/-! A callee with a known return bit can rule out a caller edge. Window
preflight may refuse before entry. A native provider may supply either
outcome. The caller must agree at every remaining continuation. -/

namespace Vive.Compiler.Optimization
open Core Reference Visibility Correspondence.Frame

structure Arm where
  ws : List CallWindow
  yes : Nat
  no : Nat

def Arm.dest (side : Arm) (ok : Bool) := if ok then side.yes else side.no
def Arm.ins (side : Arm) (name : String) (ts : List Ty) (args : List Nat) : Instr :=
  .step (.call name ts args side.ws) side.yes side.no

/-- A call changes only its actual slots. Together with visible-frame
    agreement on return, this must restore the caller's full relation. -/
def Resumes (positions : Positions) (rel : Relation) (pc : Nat) (args : List Nat) (dst : Arm) :=
  ∀ {ok s t a b}, rel pc s t →
    (∀ i ∉ args, a[i]? = s[i]?) → (∀ i ∉ args, b[i]? = t[i]?) →
    Agree (positions (dst.dest ok)) a b → rel (dst.dest ok) a b

theorem Resumes.restored (resume : Resumes positions rel pc args dst) (before : rel pc s t)
    (same : Agree (positions (dst.dest ok)) (restoreArgs (moveArgs s args) args a) (restoreArgs (moveArgs t args) args b)) :
    rel (dst.dest ok) (restoreArgs (moveArgs s args) args a) (restoreArgs (moveArgs t args) args b) :=
  resume before (Range.call_other s a args) (Range.call_other t b args) same

abbrev ExitHints := Std.HashMap String Bool

def accepts (hints : ExitHints) (proc : CheckedProc) (ok : Bool) :=
  hints[proc.decl.name]?.all (· == ok)

def returns (proc : CheckedProc) (ok : Bool) := proc.code.any fun i => match i with
  | .ret b => b == ok
  | _ => false

def exits (p : Checked) (proc : CheckedProc) (ok : Bool) :=
  accepts (Optimizer.silentReturns p) proc ok && returns proc ok

theorem exits_at {proc : CheckedProc} {pc : Nat} (hint : accepts (Optimizer.silentReturns p) proc ok)
    (site : proc.code[pc]? = some (.ret ok)) : exits p proc ok := by
  refine Bool.and_eq_true_iff.mpr ⟨hint,?_⟩
  obtain ⟨h,hit⟩ := Array.getElem?_eq_some_iff.mp site
  exact Array.any_eq_true.mpr ⟨pc,h,by simp [hit]⟩

def allowed (hints : ExitHints) (p : Checked) (name : String) (ws : List CallWindow) (ok : Bool) :=
  (!ok && !ws.isEmpty) || (p.findProc? name).any fun q => q.decl.nativeLeaf.isSome || (accepts hints q ok && returns q ok)

abbrev allows (p : Checked) := allowed (Optimizer.silentReturns p) p

theorem allows_return (lookup : p.findProc? name = some q) (ret : exits p q ok) : allows p name ws ok := by
  unfold exits at ret
  simp only [allows,allowed,lookup,Option.any_some,ret,Bool.or_true]

theorem allows_preflight (pre : prepareCall s args ws = .ok none) : allows p name ws false := by
  cases ws
  · rw [prepare_empty] at pre
    cases pre
  · rfl

theorem allows_native (lookup : p.findProc? name = some q) (leaf : q.decl.nativeLeaf.isSome) : allows p name ws ok := by
  simp only [allows,allowed,lookup,Option.any_some,leaf,Bool.true_or,Bool.or_true]

def Arity (p : Checked) (name : String) (args : List Nat) :=
  (p.findProc? name).any (·.decl.args.length == args.length)

theorem arity_eq (valid : Arity p name args) (found : p.findProc? name = some proc) :
    proc.decl.args.length = args.length := by
  simpa only [Arity,found,Option.any_some,beq_iff_eq] using valid

def windows (facts : Point) (a b : List CallWindow) := decide (a = b) || Homes.windows facts.copies.get a b

def Routes (hints : ExitHints) (p : Checked) (name : String) (src dst : Arm) :=
  ∀ ok, allowed hints p name src.ws ok → src.dest ok = dst.dest ok

instance (hints p name src dst) : Decidable (Routes hints p name src dst) := by
  unfold Routes
  infer_instance

structure Invocation (p : Checked) (workers : List Worker) (mask : Hidden) (positions : Positions) (facts : Point)
    (w : Worker) (src dst : Arm) (ts : List Ty) (args : List Nat) : Prop where
  member : w ∈ workers
  visible : exposed mask.visible (.call w.name ts args dst.ws)
  bounds : windows facts src.ws dst.ws
  route : Routes (Optimizer.silentReturns p) p w.source src dst
  count : Arity p w.source args
  input : Installs facts args src.ws w.seed
  next : ∀ ok, mask.covered (positions (dst.dest ok))

theorem Invocation.actual (r : Invocation p workers m positions facts w src dst ts args) : ∀ i ∈ args, m.visible i = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp r.visible).1

theorem Invocation.inputs (r : Invocation p workers m positions facts w src dst ts args) (held : Holds facts s) (same : Agree m s t) :
    prepareCall t args dst.ws = prepareCall s args src.ws := by
  have pm (xs : Slots) : prepareCall (m.view xs) args dst.ws = prepareCall xs args dst.ws := call r.visible
  rw [←pm t,←same,pm]
  rcases Bool.or_eq_true_iff.mp r.bounds with eq|agree
  · rw [of_decide_eq_true eq]
  · exact (prepare_congr _ _ (Homes.window_inputs held.words agree)).symm

def invocation? (p : Checked) (hints : ExitHints) (read : hints = Optimizer.silentReturns p)
    (workers : List Worker) (mask : Hidden) (positions : Positions) (facts : Point) (w : Worker) (member : w ∈ workers) (src dst : Arm) (ts : List Ty) (args : List Nat) :
    Option (PLift (Invocation p workers mask positions facts w src dst ts args)) := do
  if ok : exposed mask.visible (.call w.name ts args dst.ws) ∧ windows facts src.ws dst.ws ∧ Arity p w.source args ∧
      (∀ ok, mask.covered (positions (dst.dest ok))) then
    let entered ← w.check facts args src.ws
    if same : src.yes = dst.yes ∧ src.no = dst.no then
      have route : Routes (Optimizer.silentReturns p) p w.source src dst := fun _ _ => by simp only [Arm.dest,same.1,same.2]
      return ⟨member,ok.1,ok.2.1,route,ok.2.2.1,entered.down,ok.2.2.2⟩
    if route : Routes hints p w.source src dst then return ⟨member,ok.1,ok.2.1,read ▸ route,ok.2.2.1,entered.down,ok.2.2.2⟩
  none

end Vive.Compiler.Optimization
