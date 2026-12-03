-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Request

/-! Replay explicit host responses for a checked graph. This reader calls
    the same interpreter as the closed machine. It never runs host code. -/
namespace Vive.Core.Reference.Provider
open Machine

abbrev Driver (σ : Type) := Proc → Slots → Memory → σ → Result (Effect × σ)

def Driver.oracle (driver : Driver σ) : Oracle σ :=
  fun leaf args m state out next =>
    ∃ d, d.nativeLeaf = some leaf ∧ driver d args m state = .ok (out,next)

def Driver.advance (driver : Driver σ) (p : Checked) (policy : RunPolicy)
    (f : Frame) (stack : List Continuation) (m : Memory) (host : σ) :
    Result {s : Next × σ // Step p policy driver.oracle f stack m host s.1 s.2} :=
  match Replay.instruction p policy f stack m with
  | .error why => .error why
  | .ok (.ordinary result ran) => .ok ⟨(result,host),.ordinary ran⟩
  | .ok (.ask q) =>
    match response : driver q.callee.decl q.values m host with
    | .error message => .error message
    | .ok (out,next) =>
      .ok ⟨(.next (q.continue_ out) stack out.mem,next),
        .foreign (.dispatch q.site q.prepared q.found q.native ⟨q.callee.decl,q.native,response⟩)⟩

def Driver.run (driver : Driver σ) (p : Checked) (policy : RunPolicy) :
    (fuel : Nat) → (f : Frame) → (stack : List Continuation) → (m : Memory) → (host : σ) →
      Result {s : Stop × Memory × σ // Execution p policy driver.oracle f stack m host s.1 s.2.1 s.2.2}
  | 0,_,_,_,_ => .error "provider replay exhausted its instruction fuel"
  | fuel+1,f,stack,m,host => do
    match ← driver.advance p policy f stack m host with
    | ⟨(.stop result mem,state),step⟩ => return ⟨(result,mem,state),.stop step⟩
    | ⟨(.next frame ks mem,state),step⟩ =>
      let rest ← Driver.run driver p policy fuel frame ks mem state
      return ⟨rest.val,.next step rest.property⟩

end Vive.Core.Reference.Provider
