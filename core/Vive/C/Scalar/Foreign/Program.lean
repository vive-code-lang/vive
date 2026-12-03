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

def offer (texts : List String) (w : Worker) (current : Exit) (stack : List Program.Saved)
    (read : Worker.Resolver := Worker.resolve texts) : Option Query := do
  let .call site ← w.fetch current.label | none
  guard (read site.symbol).isNone
  let h ← resolve texts site.symbol
  let params ← site.enter h.params (fun _ => none) w.address current.store
  let req ← h.request params
  return ⟨req.symbol,req.arguments,fun r => commit w site current.store stack (req.release r) r.ok⟩

inductive BlockEffect where
  | pure (next : Program.State)
  | query (q : Query)

def effect (texts : List String) (w : Worker) (current : Exit) (stack : List Program.Saved)
    (helpers : Helpers := .specified) (read : Worker.Resolver := Worker.resolve texts) : BlockEffect :=
  match Program.step texts w current stack helpers read with
  | .undefined =>
    match offer texts w current stack read with
    | none => .pure .undefined
    | some q => .query q
  | x => .pure x

inductive Step (host : Host σ) (action : BlockEffect) (state : σ) : Program.State → σ → Prop where
  | pure (ran : action = .pure next) : Step host action state next state
  | query (req : action = .query q) (reply : host q.symbol q.arguments state r final) :
      Step host action state (q.resume r) final

inductive ExecutionWith (texts : List String) (host : Host σ) (read : Worker.Resolver) :
    Program.State → σ → Bool → Store → σ → Prop where
  | done : ExecutionWith texts host read (.returned ok store) st ok store st
  | step (run : Step host (effect texts w current stack .specified read) start next state)
      (more : ExecutionWith texts host read next state ok out final) :
      ExecutionWith texts host read (.running w current stack) start ok out final

abbrev Execution (texts : List String) (host : Host σ) := ExecutionWith texts host (Worker.resolve texts)

abbrev Service (σ : Type) := String → Words → σ → Reply × σ
def responses (service : Service σ) : Host σ := fun sym args s r t => service sym args s = (r,t)

def BlockEffect.run (provider : Service σ) (st : σ) : BlockEffect → Program.State × σ
  | .pure next => (next,st)
  | .query q =>
    let (r,state) := provider q.symbol q.arguments st
    (q.resume r,state)

def run (texts : List String) (provider : Service σ) (fuel : Nat) (next : Program.State × σ)
    (read : Worker.Resolver := Worker.resolve texts) : Program.State × σ :=
  match fuel,next with
  | n+1,(.running w current stack,st) => run texts provider n ((effect texts w current stack .specified read).run provider st) read
  | _,out => out

end Vive.C.Scalar.Foreign
