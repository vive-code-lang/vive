-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Program
import Vive.C.Scalar.Foreign.Stage

/-! Execution in an open C unit. An ordinary invocation first resolves
    to a scalar worker. A call to a parsed foreign adapter offers one
    synchronous request to the host and resumes on the selected edge.
    One such transaction counts as a caller block. -/
namespace Vive.C.Scalar.Foreign

structure Query where
  symbol : String
  arguments : Words
  resume : Reply → Program.State

def commit (w : Worker) (site : Invocation) (store : Store) (stack : List Program.Saved)
    (params : Option Store) (ok : Bool) : Program.State :=
  match params with
  | none => .undefined
  | some ps => .running w ⟨site.exit ok,site.restore w.address store ps⟩ stack

def offer (texts : List String) (w : Worker) (current : Exit) (stack : List Program.Saved) : Option Query := do
  let .call site ← w.fetch current.label | none
  guard (Worker.resolve texts site.symbol).isNone
  let h ← resolve texts site.symbol
  let params ← site.enter h.params (fun _ => none) w.address current.store
  let req ← h.request params
  return ⟨req.symbol,req.arguments,fun r => commit w site current.store stack (req.release r) r.ok⟩

inductive BlockEffect where
  | pure (next : Program.State)
  | query (q : Query)

def effect (texts : List String) (w : Worker) (current : Exit) (stack : List Program.Saved)
    (helpers : Helpers := .specified) : BlockEffect :=
  match Program.step texts w current stack helpers with
  | .undefined =>
    match offer texts w current stack with
    | none => .pure .undefined
    | some q => .query q
  | x => .pure x

inductive Step (host : Host σ) (action : BlockEffect) (state : σ) : Program.State → σ → Prop where
  | pure (ran : action = .pure next) : Step host action state next state
  | query (req : action = .query q) (reply : host q.symbol q.arguments state r final) :
      Step host action state (q.resume r) final

inductive Execution (texts : List String) (host : Host σ) : Program.State → σ → Bool → Store → σ → Prop where
  | done : Execution texts host (.returned ok store) st ok store st
  | step (run : Step host (effect texts w current stack) start next state)
      (more : Execution texts host next state ok out final) : Execution texts host (.running w current stack) start ok out final

abbrev Service (σ : Type) := String → Words → σ → Reply × σ
def responses (service : Service σ) : Host σ := fun sym args s r t => service sym args s = (r,t)

def BlockEffect.run (provider : Service σ) (st : σ) : BlockEffect → Program.State × σ
  | .pure next => (next,st)
  | .query q =>
    let (r,state) := provider q.symbol q.arguments st
    (q.resume r,state)

def run (texts : List String) (provider : Service σ) : Nat → Program.State × σ → Program.State × σ
  | n+1,(.running w current stack,st) => run texts provider n ((effect texts w current stack).run provider st)
  | _,out => out

end Vive.C.Scalar.Foreign
