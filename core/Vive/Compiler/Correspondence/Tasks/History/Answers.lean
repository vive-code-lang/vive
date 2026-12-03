-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Receipt
import Vive.Compiler.Correspondence.Tasks.History.Completion

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Activation)
open Scheduling (Side)
open Prefix (Values Demand)
open Reply (Outcome signature)

def Returned.payload (r : Returned) (d : Demand) := Reply.fields r.slots (signature d).slots

theorem Returned.value_eq (r : Returned) (d : Demand) :
    r.value d = if r.ok then .values (r.payload d) else .refused := rfl

abbrev Answer := Protocol.Answer Demand ByteView

def Answer.answered (p : Checked) (values : Values) (log : List Stamp) (tag : Bool) (a : Answer) :=
  Assignment values a.worker a.window a.start ∧ Part p a.address log (.active a.start) a.returned ∧ a.returned.ok = tag

def Answer.payload (a : Answer) := a.returned.payload a.worker

def launched (fore : Option Demand) (windows : List ByteView) (last : ByteView) :=
  if fore.isSome then windows ++ [last] else windows

def Complete (p : Checked) (v : Values) (log : List Stamp) (jobs : List Demand) (windows : List ByteView)
    (results : List (Option Reference.Value)) :=
  ∃ answers : List Answer, answers.map Protocol.Answer.worker = jobs ∧ answers.map Protocol.Answer.window = windows ∧
    (∀ a ∈ answers, a.answered p v log true) ∧ results = answers.reverse.flatMap Answer.payload

def Declined (log : List Stamp) (worker : Demand) :=
  ∃ path a site, Parallel.site a.frame.proc a.frame.pc = .ok site ∧ site.right.name = worker.target.name ∧ declined a site path log

/-- On success every lexical role has an actual successful answer.
    The generated payload stores groups from the foreground back
    to the first launch, keeping each group's field order. -/
theorem Receipt.values (r : Receipt p v log addr jobs fore windows last result) (ok : result = .values xs) :
    Complete p v log (jobs ++ fore.toList) (launched fore windows last) xs :=
  Protocol.Receipt.values r ok

/-- A scope refusal identifies a concrete worker on the original
    selected trace that refused out of its call. -/
theorem Receipt.refused (r : Receipt p v log addr jobs fore windows last result) (ok : result = .refused) :
    ∃ a : Answer, a.answered p v log false ∧ a.worker ∈ jobs ++ fore.toList :=
  Protocol.Receipt.refused r ok

/-- Launch error identifies the first declined job after a
    possibly empty prefix of successful lexical workers. -/
theorem Receipt.declined (r : Receipt p v log addr jobs fore windows last result) (ok : result = .declined) :
    ∃ (prefix_ : List Answer) (worker : Demand) (rest : List Demand), jobs = prefix_.map Protocol.Answer.worker ++ worker :: rest ∧
      (∀ a ∈ prefix_, a.answered p v log true) ∧ Declined log worker :=
  Protocol.Receipt.declined r ok

end Vive.Compiler.Correspondence.Tasks.History
