import Vive.Values.FiniteWorker
import Vive.Values.Reference.Machine

namespace Vive.Values.FiniteWorker

open Reference

variable {α : Type} [DecidableEq α] {provider : CheckedProc → Option α}

def Cursor.ofMachine (f : Machine.Frame) (stack : List Machine.Continuation) : Cursor :=
  ⟨f.proc, f.pc, stack.map fun k => ⟨k.caller.proc, k.yes, k.no⟩⟩

/-- The projection retains the control point and caller stack of every ordinary
    transition. Recognized foreign instructions have no ordinary machine step. -/
private def agrees (h : Head α) (out : Machine.Next) : Prop :=
  match h, out with
  | .outside, _ => True
  | .localStep choices, .next frame stack _ => Cursor.ofMachine frame stack ∈ choices
  | .halt ok, .stop (.returned actual _) _ => ok = actual
  | _, _ => False

private theorem branch_member (f : Machine.Frame) (stack : List Machine.Continuation)
    (ok : Bool) (slots : Slots) :
    Cursor.ofMachine {f with pc := if ok then yes else no, slots} stack ∈
      branches (Cursor.ofMachine f stack) yes no := by
  by_cases same : yes = no <;> cases ok <;> simp [branches, same, Cursor.ofMachine, Cursor.atPC]

omit [DecidableEq α] in
private theorem primitive {f : Machine.Frame} {stack : List Machine.Continuation}
    (result : (do
        let e ← runOp policy f.slots mem op
        pure (.next {f with pc := if e.ok then yes else no, slots := e.slots} stack e.mem : Machine.Next)) =
      .ok out) : agrees (.localStep (branches (Cursor.ofMachine f stack) yes no) : Head α) out := by
  cases ran : runOp policy f.slots mem op with
  | error _ => simp [ran, bind, Except.bind] at result
  | ok e =>
    simp only [ran, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at result
    subst out
    exact branch_member _ _ _ _

omit [DecidableEq α] in
private theorem advance_agrees (p : Checked) (provider : CheckedProc → Option α)
    (actual : Machine.advance p policy f stack mem = .ok out) :
    agrees (head p provider (Cursor.ofMachine f stack)) out := by
  cases site : f.proc.code[f.pc]? with
  | none => simp [head, Cursor.ofMachine, site, agrees]
  | some instr =>
    cases instr with
    | fault => simp [head, Cursor.ofMachine, site, agrees]
    | jump pc =>
      simp [Machine.advance, site, pure, Except.pure] at actual
      subst out
      simp [head, Cursor.ofMachine, Cursor.atPC, site, agrees]
    | ret ok =>
      cases stack with
      | nil =>
        simp [Machine.advance, site, pure, Except.pure] at actual
        subst out
        simp [head, Cursor.ofMachine, site, resume, agrees]
      | cons k ks =>
        simp [Machine.advance, site, pure, Except.pure] at actual
        subst out
        simp [head, Cursor.ofMachine, site, resume, agrees]
    | step op yes no =>
      cases op
      case joinStart => simp [head, Cursor.ofMachine, site, agrees]
      case call name _ args windows =>
        cases windows with
        | cons _ _ => simp [head, Cursor.ofMachine, site, call, agrees]
        | nil =>
          cases resolved : p.findProc? name with
          | none => simp [head, Cursor.ofMachine, site, call, -Checked.findProc?_eq, resolved, agrees]
          | some q =>
            cases foreign : q.decl.foreignSymbol.isSome with
            | true =>
              simp [Machine.advance, site, prepare_empty, Machine.findProc, -Checked.findProc?_eq,
                resolved, foreign, bind, Except.bind, pure, Except.pure] at actual
            | false =>
              simp [Machine.advance, site, prepare_empty, Machine.findProc, -Checked.findProc?_eq,
                resolved, foreign, bind, Except.bind, pure, Except.pure] at actual
              subst out
              simp [head, Cursor.ofMachine, site, call, -Checked.findProc?_eq, resolved, foreign, agrees, Machine.frame]
      all_goals
        simp only [head, Cursor.ofMachine, site]
        simp only [Machine.advance, site] at actual
        exact primitive actual

/-- The prefix extends through an actual, successful ordinary machine step for
    arbitrary live slot values, suspended callers, memory and allocation policy. -/
theorem actual_step (accepted : infer p provider fuel q = some word)
    (ran : Prefix (head p provider) n ⟨q,0,[]⟩ word (Cursor.ofMachine f stack) rest)
    (actual : Machine.advance p policy f stack mem = .ok (.next g ks final)) :
    Prefix (head p provider) (n+1) ⟨q,0,[]⟩ word (Cursor.ofMachine g ks) rest := by
  have covered := advance_agrees p provider actual
  cases atHead : head p provider (Cursor.ofMachine f stack) with
  | outside => exact False.elim (supported_prefix accepted ran atHead)
  | interact event after => simp [atHead, agrees] at covered
  | halt ok => simp [atHead, agrees] at covered
  | localStep after =>
    apply ran.snoc
    exact .localStep atHead (by simpa [atHead, agrees] using covered)

structure State where
  frame : Machine.Frame
  stack : List Machine.Continuation
  memory : Memory

def State.cursor (s : State) := Cursor.ofMachine s.frame s.stack

/-- A committed library interaction has the checked continuation. The provider
    supplies its result slots and memory. Ordinary transitions use the original
    reference machine with its actual frames and memory. -/
inductive History (p : Checked) (provider : CheckedProc → Option α) (policy : RunPolicy)
    (start : State) : Nat → List α → State → Prop where
  | nil : History p provider policy start 0 [] start
  | ordinary (earlier : History p provider policy start n seen s)
      (ran : Machine.advance p policy s.frame s.stack s.memory = .ok (.next f stack mem)) :
      History p provider policy start (n+1) seen ⟨f,stack,mem⟩
  | interaction (earlier : History p provider policy start n seen s)
      (committed : head p provider s.cursor = .interact event next.cursor) :
      History p provider policy start (n+1) (seen ++ [event]) next

private theorem projected (accepted : infer p provider fuel q = some word)
    (entry : start.cursor = ⟨q,0,[]⟩) (ran : History p provider policy start n seen s) :
    ∃ rest, word = seen ++ rest ∧ Prefix (head p provider) n ⟨q,0,[]⟩ word s.cursor rest := by
  induction ran with
  | nil => exact ⟨word, rfl, by rw [entry]; exact .nil⟩
  | ordinary _ actual ih =>
    obtain ⟨rest, splitWord, path⟩ := ih
    exact ⟨rest, splitWord, actual_step accepted path actual⟩
  | interaction _ committed ih =>
    obtain ⟨rest, splitWord, path⟩ := ih
    obtain ⟨tail,rfl⟩ := next_event accepted path committed
    exact ⟨tail, by simpa using splitWord, path.snoc (.interact committed)⟩

/-- Every history of actual ordinary steps and committed provider events has
    fewer turns than the admitted budget. -/
theorem history_bound (accepted : infer p provider fuel q = some word)
    (entry : start.cursor = ⟨q,0,[]⟩) (ran : History p provider policy start n seen s) : n < fuel := by
  obtain ⟨_,_,path⟩ := projected accepted entry ran
  exact bounded_prefix accepted path

/-- Any actual stop reached by such a history has the full inferred word and
    is a success carrying the reference machine's returned slots. -/
theorem history_return (accepted : infer p provider fuel q = some word)
    (entry : start.cursor = ⟨q,0,[]⟩) (ran : History p provider policy start n seen s)
    (actual : Machine.advance p policy s.frame s.stack s.memory = .ok (.stop out final)) :
    seen = word ∧ ∃ slots, out = .returned true slots := by
  obtain ⟨rest,splitWord,path⟩ := projected accepted entry ran
  have matched := advance_agrees p provider actual
  change agrees (head p provider s.cursor) (.stop out final) at matched
  cases atHead : head p provider s.cursor with
  | outside => exact False.elim (supported_prefix accepted path atHead)
  | localStep _ => simp [atHead, agrees] at matched
  | interact _ _ => simp [atHead, agrees] at matched
  | halt ok =>
    obtain ⟨rfl,rfl⟩ := complete_word accepted path atHead
    cases out with
    | fault _ => simp [atHead, agrees] at matched
    | returned done_ slots =>
      have same : true = done_ := by simpa [atHead, agrees] using matched
      exact ⟨by simpa using splitWord.symm, ⟨slots, by rw [same]⟩⟩

end Vive.Values.FiniteWorker
