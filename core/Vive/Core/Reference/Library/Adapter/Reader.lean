-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Proof

/-! Follow an adapter through its actual local instructions and selected
    callees. A library supplies a proved summary for each loop and facts
    about its symbolic inputs. All other steps must be checked here. -/
namespace Vive.Core.Reference.Library.Adapter
open Machine
variable {I W V : Type}

abbrev Comparison (e : World I W V) (f : IR.Cmp) (a b : Number W) :=
  {result : Bool // ∀ x, f.eval ((e x).number a) ((e x).number b) = result}

abbrev Calculation (e : World I W V) (f : IR.Bin) (a b : Number W) :=
  {result : Number W // ∀ x, f.eval ((e x).number a) ((e x).number b) = (e x).number result}

abbrev Summarize (e : World I W V) (p : Checked) :=
  (proc : CheckedProc) → (s : Template W V) → (m : Nat) → Option (Summary e p (entry e proc s) m)

structure Reader (e : World I W V) (p : Checked) where
  compare : (f : IR.Cmp) → (a b : Number W) → Option (Comparison e f a b) := fun _ _ _ => none
  calculate : (f : IR.Bin) → (a b : Number W) → Option (Calculation e f a b) := fun _ _ _ => none
  primitive : (op : Op) → (s : Template W V) → (m : Nat) → Option (Effect e op s m) := fun _ _ _ => none
  worker : Summarize e p := fun _ _ _ => none

namespace Reader
variable [DecidableEq W] [DecidableEq V] {e : World I W V} {p : Checked}

private def cmp (r : Reader e p) (f : IR.Cmp) (a b : Number W) : Option (Comparison e f a b) :=
  match a,b with
  | .lit x, .lit y => some ⟨f.eval x y, fun _ => rfl⟩
  | x,y =>
    if h : x = y then some ⟨f.eval 0 0, fun _ => by rw [h]; cases f <;> simp [IR.Cmp.eval]⟩
    else r.compare f x y

private def bin (r : Reader e p) (f : IR.Bin) (a b : Number W) : Option (Calculation e f a b) :=
  match a,b with
  | .lit x, .lit y => some ⟨.lit (f.eval x y), fun _ => rfl⟩
  | x,y => r.calculate f x y

def number (s : Template W V) (arg : Arg) : Option {n // s.number? arg = some n} :=
  match s.number? arg with
  | some n => some ⟨n,rfl⟩
  | none => none

def object (s : Template W V) (i : Nat) : Option {v // s.object? i = some v} :=
  match s.object? i with
  | some v => some ⟨v,rfl⟩
  | none => none

omit [DecidableEq W] [DecidableEq V] in
private theorem live (a : Env W V) {s : Template W V} (h : s[i]? = some sym) (filled : sym ≠ .vacant) :
    ∃ v, a.value sym = some v ∧ liveAt (a.slots s) i = .ok v := by
  cases sym with
  | vacant => contradiction
  | word w => exact ⟨_,rfl,a.live h rfl⟩
  | object o => exact ⟨_,rfl,a.live h rfl⟩

/-- Check one local primitive using the symbolic inputs and library-specific facts. -/
def effect? (r : Reader e p) (op : Op) (s : Template W V) (m : Nat) :
    Option (Effect e op s m) := do
  match op with
  | .set dst arg =>
    let ⟨a,h⟩ ← number s arg
    return ⟨true,s.set! dst (.word a),m,fun x => by
      simp only [runOp,Env.arg _ h,Env.put,Env.value,bind,Except.bind,pure,Except.pure]⟩
  | .cmp f lhs rhs =>
    let ⟨a,h⟩ ← number s lhs
    let ⟨b,g⟩ ← number s rhs
    let ⟨ok,eq⟩ ← r.cmp f a b
    return ⟨ok,s,m,fun x => by
      simp only [runOp,Env.arg _ h,Env.arg _ g,eq x,bind,Except.bind,pure,Except.pure]⟩
  | .select f dst lhs rhs yes no =>
    let ⟨a,h⟩ ← number s lhs
    let ⟨b,g⟩ ← number s rhs
    let ⟨ok,eq⟩ ← r.cmp f a b
    let ⟨value,hit⟩ ← number s (if ok then yes else no)
    return ⟨true,s.set! dst (.word value),m,fun x => by
      simp only [runOp,Env.arg _ h,Env.arg _ g,eq x,Env.arg _ hit,Env.put,Env.value,
        bind,Except.bind,pure,Except.pure]⟩
  | .bin f dst lhs rhs =>
    let ⟨a,h⟩ ← number s lhs
    let ⟨b,g⟩ ← number s rhs
    let ⟨out,eq⟩ ← r.bin f a b
    return ⟨true,s.set! dst (.word out),m,fun x => by
      simp only [runOp,Env.arg _ h,Env.arg _ g,eq x,Env.put,Env.value,bind,Except.bind,pure,Except.pure]⟩
  | .clear i =>
    return ⟨true,s.set! i .vacant,m,fun _ => by simp only [runOp,Env.put,Env.value,pure,Except.pure]⟩
  | .move src dst =>
    match h : s[src]? with
    | some sym =>
      if filled : sym ≠ .vacant then
        return ⟨true,(s.set! src .vacant).set! dst sym,m,fun x => by
          obtain ⟨v,eq,got⟩ := live (e x) h filled
          simp only [runOp,got,bind,Except.bind,pure,Except.pure,Env.put,eq]; rfl⟩
      none
    | none => none
  | .drop i =>
    match h : s[i]? with
    | some (.word a) =>
      return ⟨true,s.set! i .vacant,m,fun x => by
        have got : liveAt ((e x).slots s) i = .ok (.word ((e x).number a)) := (e x).live h rfl
        simp only [runOp,Env.put,got,release,Env.value,bind,Except.bind,pure,Except.pure]⟩
    | _ => r.primitive (.drop i) s m
  | op => r.primitive op s m

private def walk (r : Reader e p) (invoke : Summarize e p) (q : CheckedProc) :
    Nat → (pc : Nat) → (s : Template W V) → (m : Nat) → Option (Summary e p (site e q pc s) m)
  | 0, _, _, _ => none
  | fuel+1, pc, s, m => do
    match h : q.code[pc]? with
    | some (.ret _) => return .ret h
    | some (.jump dst) => return .jump h (← walk r invoke q fuel dst s m)
    | some (.step (.call name _ args []) y n) =>
      match target : findProc p name with
      | .error _ => none
      | .ok callee =>
        if plain : callee.decl.nativeLeaf.isSome = false then
          let worker ← invoke callee (s.gather args) m
          if enough : args.length ≤ worker.out.size then
            let rest ← walk r invoke q fuel (if worker.ok then y else n) (s.restore args worker.out) worker.final
            return .call h target plain worker enough rest
        none
    | some (.step op y n) =>
      let effect ← effect? r op s m
      let rest ← walk r invoke q fuel (if effect.ok then y else n) effect.out effect.final
      return .step h effect rest
    | _ => none

private def run? (r : Reader e p) : Nat → Summarize e p
  | 0, _, _, _ => none
  | depth+1, q, s, m => do
    if let some summary := r.worker q s m then return summary
    let count := q.decl.locals.length
    if h : VacantLocals q count then
      let summary ← walk r (run? r depth) q q.code.size 0 (s.enter count) m
      return summary.enter h
    none

/-- Inline acyclic adapter calls, stopping at any worker with a proven
    summary. One branch is followed for the entire class of inputs. -/
def summarize? (r : Reader e p) : Summarize e p := run? r p.procs.length

end Reader
/-- Compare the observed return with a specification of the public slots.
    Private locals are intentionally outside the caller's contract. -/
structure CheckedReturn (e : World I W V) (p : Checked) (q : CheckedProc)
    (args out : Template W V) (ok guardOnly : Bool) (start final : Nat) where
  cost : Cost
  executes : ∀ x, Returns p (e x).policy (cost.bound (e x).units) (entry e q args x)
    ((e x).memory start) ok ((e x).slots out) ((e x).memory final)
  preflight : guardOnly = true → ∀ x, Preflight (e x).policy (entry e q args x) ((e x).memory start)

@[nospecialize] def Reader.check [DecidableEq W] [DecidableEq V] {e : World I W V} (r : Reader e p)
    (q : CheckedProc) (args out : Template W V) (ok : Bool) (guardOnly := false) (start final := 0) :
    Option (CheckedReturn e p q args out ok guardOnly start final) := do
  let answer ← r.summarize? q args start
  if h : answer.ok = ok ∧ answer.final = final ∧ answer.out.toList.take out.size = out.toList ∧
      (guardOnly = true → answer.guardOnly = true) then
    return ⟨answer.cost,fun x => by
      obtain ⟨s,ran,prefix_⟩ := answer.returns x
      exact ⟨s,by rwa [h.1,h.2.1] at ran,(e x).truncate h.2.2.1 prefix_⟩,
      fun g => answer.preflight (h.2.2.2 g)⟩
  none

end Vive.Core.Reference.Library.Adapter
