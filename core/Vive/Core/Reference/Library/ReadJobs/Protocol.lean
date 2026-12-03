-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Visible

/-! The worker protocol of pending-read.vive. Cancellation preserves
    the same handle on both answers. Join consumes it, including when
    join reports refusal. The two-job client settles its first job
    even when the second start fails. -/
namespace Vive.Core.Reference.Library.ReadJobs

open Dialogue

def startReply : Replies := ⟨#[.keep 0,.word],#[.keep 0,.vacant]⟩
def cancelReply : Replies := ⟨#[.keep 0],#[.keep 0]⟩
def joinReply : Replies := ⟨#[.vacant,.word,.word],#[.vacant,.vacant,.vacant]⟩

def ports : Ports
  | .external "vw_start" => some startReply
  | .external "vw_cancel" => some cancelReply
  | .external "vw_join" => some joinReply
  | _ => none

def start (job : Cell) := Script.call (.external "vw_start") #[job,.vacant] startReply
def cancel (handle : Cell) := Script.call (.external "vw_cancel") #[handle] cancelReply
def join (handle : Cell) := Script.call (.external "vw_join") #[handle,.vacant,.vacant] joinReply

def packed (level slot : Nat) : Cell := .object (.tuple [.word (.ref (level,slot))])

inductive Client
  | readStart | readCancel | readJoin | cancelAndJoin | readJobs
  deriving DecidableEq, Repr

def Client.named : String → Option Client
  | "read_start" => some .readStart
  | "read_cancel" => some .readCancel
  | "read_join" | "read_join_cancelling" => some .readJoin
  | "cancel_and_join" => some .cancelAndJoin
  | "read_jobs" => some .readJobs
  | _ => none

def Client.inputs : Client → Cells
  | .readStart => #[wordAt 0 0,.vacant]
  | .readCancel => #[packed 0 0,.vacant]
  | .readJoin | .cancelAndJoin => #[packed 0 0,.vacant,.vacant]
  | .readJobs => #[wordAt 0 0,wordAt 0 1,.vacant,.vacant,.vacant,.vacant]

private def joined (handle : Cell) : Script :=
  join handle (.done true #[.vacant,wordAt 0 1,wordAt 0 2]) (.done false #[.vacant,.vacant,.vacant])

private def failed (calls : Nat) : Script :=
  .done false #[wordAt calls 0,wordAt calls 1,.vacant,.vacant,.vacant,.vacant]

/-- Only completed joins supply result words. The first pair comes
    from the first join, and the second pair from the second join. -/
private def both : Script :=
  .done true #[wordAt 5 0,wordAt 5 1,wordAt 1 1,wordAt 1 2,wordAt 0 1,wordAt 0 2]

private def work : Script :=
  let first := wordAt 1 1
  let second := wordAt 0 1
  let finish := join (shift (shift second))
  let settle := join (shift first) (finish both (failed 5)) (finish (failed 5) (failed 5))
  let alone := join (shift first) (failed 4) (failed 4)
  start (wordAt 0 0)
    (start (wordAt 1 1) (cancel first settle settle) (cancel first alone alone))
    (failed 1)

def Client.script : Client → Script
  | .readStart =>
    start (wordAt 0 0) (.done true #[wordAt 1 0,packed 0 1]) (.done false #[wordAt 1 0,.vacant])
  | .readCancel =>
    cancel (wordAt 0 0) (.done true #[.vacant,packed 1 0]) (.done false #[packed 1 0,.vacant])
  | .readJoin => joined (wordAt 0 0)
  | .cancelAndJoin => let done_ := joined (wordAt 1 0); cancel (wordAt 0 0) done_ done_
  | .readJobs => work

def Client.verified (client : Client) (p : Checked) (q : CheckedProc) : Bool :=
  decide (dialogue? ports p q client.inputs = some client.script)

theorem Client.implements {client : Client} (ok : client.verified p q) :
    Implements p q client.inputs client.script := dialogue_sound (of_decide_eq_true ok)

end Vive.Core.Reference.Library.ReadJobs
