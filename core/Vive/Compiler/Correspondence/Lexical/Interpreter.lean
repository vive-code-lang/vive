-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Program
import Vive.Compiler.Correspondence.Regions.Evaluator

/-! A concrete interpretation of a block follows its lexical scope and
    records each completed request. The evaluation budget bounds loop
    iterations along a nested path. The relational specification covers
    all finite paths. -/
namespace Vive.Compiler.Correspondence.Lexical
abbrev Answerer := String → List UInt64 → Option (Option Packet)
def permits (p : Answerer) (e : Event) := p e.name e.args = some e.answer
abbrev Interpreter (r : Region Event α β) := Region.Evaluator permits r

def Computation.execute (p : Answerer) : Computation α → Option (List Event × α)
  | .done x => some ([],x)
  | .early _ => none
  | .ask n args k => do
    let reply ← p n args
    let (log,v) ← execute p (k reply)
    return (⟨n,args,reply⟩::log,v)

theorem Computation.execute_sound {task : Computation α} (h : task.execute p = some (log,x)) :
    task.Run log x ∧ Region.Allowed (permits p) log := by
  induction task generalizing log x with
  | early _ => cases h
  | done a => cases h; exact ⟨.done,by simp [Region.Allowed]⟩
  | ask n args k ih =>
    cases r : p n args with
    | none => simp [execute,r] at h
    | some reply =>
      cases s : (k reply).execute p with
      | none => simp [execute,r,s] at h
      | some pair =>
        obtain ⟨l,b⟩ := pair
        simp [execute,r,s] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨src,allowed⟩ := ih reply s
        exact ⟨.ask src,List.forall_mem_cons.mpr ⟨r,allowed⟩⟩

theorem Computation.Run.execute {task : Computation α} (run : task.Run log x) (ok : Region.Allowed (permits p) log) :
    task.execute p = some (log,x) := by
  induction run with
  | done => rfl
  | ask _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    dsimp [permits] at head
    simp [Computation.execute,head,ih tail]

namespace Interpreter

def compute (f : α → Computation β) : Interpreter (Computation.action f) where
  exec := fun _ p a => (f a).execute p
  sound := Computation.execute_sound
  enough := fun h => ⟨0,fun _ ok => Computation.Run.execute h ok⟩

def after (a : Interpreter r) (b : Interpreter s) : Interpreter (Lexical.after r s) :=
  a.seq (b.cases (.pure Sum.inr))

def select (cond : Scalar) (a : Interpreter r) (b : Interpreter s) : Interpreter (Lexical.select cond r s) :=
  (compute (choice cond)).seq ((a.cases b).cases (.pure Sum.inr))

private def handlers (arms : Arms) {r : Fin arms.size → Action} (cases_ : ∀ i, Interpreter (r i)) :
    Interpreter (fun (x : Fin arms.size × Scope) tr out => arms.handler r x.1 x.2 tr out) :=
  let one := fun (i : Fin arms.size) => (cases_ i).seq (.pure (Flow.remove arms[i].names.length))
  ⟨fun n p a => (one a.1).exec n p a.2,fun {_ _ a _ _} h => (one a.1).sound h,
    fun {a _ _} h => (one a.1).enough h⟩

def inspect (arms : Arms) (e : Scalar) {r : Fin arms.size → Action} (cases_ : ∀ i, Interpreter (r i)) :
    Interpreter (arms.run e r) :=
  (compute (arms.subject e)).seq ((handlers arms cases_).cases (.pure Sum.inr))

def iteration (cond : Scalar) (b : Interpreter r) : Interpreter (Lexical.iteration cond r) :=
  (select cond b (.pure (fun (s : Scope) => (.inr (.leave s) : Flow)))).seq (.pure Flow.recur)

def count (name : String) (bound : Scalar) (body : Interpreter r) (rest : Interpreter s) :
    Interpreter (Count.run name bound r s) :=
  let pass := after (body.seq (.pure Count.finish)) (compute (Count.advance name))
  after (compute (Count.setup name bound))
    (after (iteration Count.condition pass).loop ((Region.Evaluator.pure Count.exitScope).seq rest))

end Interpreter

open Interpreter (compute) in
def Block.interpreter : (b : Block) → Interpreter b.run
  | .done => .pure Sum.inl
  | .declare n d e b => Interpreter.after (compute (enter true n.text d e)) (b.interpreter.seq (.pure Flow.pop))
  | .assign n d e b => Interpreter.after (compute (enter false n.text d e)) b.interpreter
  | .inspect _ e arms cases_ b => Interpreter.after (Interpreter.inspect arms e (fun i => (cases_ i).interpreter)) b.interpreter
  | .branch _ e y n b => Interpreter.after (Interpreter.select e y.interpreter n.interpreter) b.interpreter
  | .loop _ e body b => Interpreter.after (Interpreter.iteration e body.interpreter).loop b.interpreter
  | .count n _ v a b => Interpreter.count n.text v a.interpreter b.interpreter
  | .transfer _ again => .pure fun (s : Scope) => (.inr (if again then .again s else .leave s) : Flow)
  | .ret _ v => compute (returnValue v)

def Procedure.interpreter (p : Procedure) : Interpreter p.run :=
  (Region.Evaluator.pure (arguments p)).seq (p.body.interpreter.cases (.pure Sum.inr))

abbrev Output := List Event × Option Packet

private def publish : Option (List Event × Flow) → Option Output
  | some (log,.inr (.answer r)) => some (log,r)
  | _ => none

@[simp] private theorem published : publish x = some (log,v) ↔ x = some (log,.inr (.answer v)) := by
  rcases x with _ | ⟨l,_|(n|n|w)⟩ <;> simp [publish]

def Procedure.execute (p : Procedure) (fuel : Nat) (reply : Answerer) (args : List UInt64) : Option Output :=
  publish (p.interpreter.exec fuel reply args)

theorem Procedure.sound {p : Procedure} (h : p.execute k reply args = some (log,r)) :
    p.yields args log r ∧ Region.Allowed (permits reply) log :=
  p.interpreter.sound (published.mp h)

theorem Procedure.enough {p : Procedure} (h : p.yields args log r) :
    ∃ n, ∀ {k reply}, n ≤ k → Region.Allowed (permits reply) log → p.execute k reply args = some (log,r) := by
  obtain ⟨n,b⟩ := p.interpreter.enough h
  exact ⟨n,fun hk allowed => published.mpr (b hk allowed)⟩

end Vive.Compiler.Correspondence.Lexical
