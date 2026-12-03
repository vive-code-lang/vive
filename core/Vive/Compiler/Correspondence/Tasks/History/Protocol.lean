-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Gate
import Vive.Compiler.Correspondence.Tasks.Reply.Outcome

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Activation)
open Scheduling (Side)
open Interleaving (suspend plainCut)
open Reply (Outcome Signature)

/-- A worker's lexical role determines the symbol, result ABI
    and expected initial activation on the issued task. -/
structure Protocol (Job Input : Type) where
  symbol : Job → String
  outputABI : Job → Signature
  assigned : Job → Input → Activation → Prop

namespace Protocol
variable {Job Input : Type}

def value (v : Protocol Job Input) (t : Returned) (d : Job) := (v.outputABI d).buffer.outcome t.ok t.slots

/-- A lexical account of a completed scope. Every issued pair
    identifies its launch and merge in the same concrete history.
    Each worker has its own complete chronological subtrace on
    its assigned inputs. Denial stops further
    launches while siblings already running reach their returns. -/
inductive Receipt (p : Checked) (v : Protocol Job Input) (log : List Stamp) :
    List Side → List Job → Option Job → List Input → Input → Outcome → Prop where
  | idle : Receipt p v log addr [] none [] last (.values [])
  | foreground (who : v.assigned d last a) (ran : Part p addr log (.active a) reply) :
    Receipt p v log addr [] (some d) [] last (v.value reply d)
  | unstarted (site : Parallel.site a.frame.proc a.frame.pc = .ok call)
      (worker : call.right.name = v.symbol d) (no : declined a call addr log) :
    Receipt p v log addr (d :: ds) fore (window :: views) last .declined
  | forked (site : Parallel.site a.frame.proc a.frame.pc = .ok call)
      (start : issued a call left right addr log) (who : v.assigned d window right)
      (first : Part p (addr ++ [.left]) log (.active left) x)
      (second : Part p (addr ++ [.right]) log (.active right) y)
      (join : marker addr (suspend a call) call plainCut x y held bank w ∈ log)
      (later : Receipt p v log (addr ++ [.left]) ds fore views last result) :
    Receipt p v log addr (d :: ds) fore (window :: views) last (Reply.combine result (v.value y d))



end Protocol

end Vive.Compiler.Correspondence.Tasks.History
