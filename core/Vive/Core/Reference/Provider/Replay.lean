-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Call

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
  match ran : Machine.advance p policy f stack m with
  | .ok result => .ok ⟨(result,host),.ordinary ran⟩
  | .error error =>
    match site : f.proc.code[f.pc]? with
    | some (.step (.call name _ xs ws) yes no) =>
      match prepared : prepareCall f.slots xs ws, found : findProc p name with
      | .ok (some (args,parents)), .ok callee =>
        match native : callee.decl.nativeLeaf with
        | some _ =>
          match response : driver callee.decl args m host with
          | .error message => .error message
          | .ok (out,next) =>
            .ok ⟨(.next (resume f xs parents yes no out) stack out.mem,next),
              .foreign (.dispatch site prepared found native ⟨callee.decl,native,response⟩)⟩
        | none => .error error
      | _,_ => .error error
    | _ => .error error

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
