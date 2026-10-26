import Vive.LowLevel
import Vive.Std.Manifest

/-! Native adapters for the standard library. Each checked operation either
uses the backend's system primitive lowering, tests a C expression, or takes a
fixed control-flow edge after running its statements. -/
namespace Vive.Std.Native

inductive Primitive where
  | system (op : System.Op)
  | test (expr : String)
  | step (code : List String) (ok : Bool)

private def channel : Channel.Op → Frontend.Result Primitive
  | .send wait (.word v) => return .test s!"vive_channel_send({wait}, UINT64_C({v}))"
  | .recv wait .word => return .test s!"vive_channel_recv({wait}, NULL)"
  | .send _ (.bit _) | .recv _ .bit => throw "the native FIFO carries words"
  | .close side => return .step [s!"vive_channel_close({side == .tx});"] true
  | .matches (.word v) => return .test s!"vive_channel_matches(UINT64_C({v}))"
  | .matches (.bit _) => return .step [] false -- Every packet in the native FIFO is a word.
  | .wasClosed => return .test "vive_channel_peer_closed()"

def lower (op : Standard.Op) (reg : Nat → String := fun i => s!"w[{i}]") : Frontend.Result Primitive :=
  match op with
  | .inl (.system op) => return .system op
  | .inl (.channel op) => channel op
  | .inl (.sendWord wait i) => return .test s!"vive_channel_send({wait}, {reg i})"
  | .inl (.recvWord wait i) => return .test s!"vive_channel_recv({wait}, &{reg i})"
  | .inr (.inl (.publish v)) => return .test s!"vive_publish(\"{v}\")"
  | .inr (.inl .poll) => return .test "vive_acquire_publication()"
  | .inr (.inl .read) => return .step ["vive_read_published();"] true
  | .inr (.inr .poll) => return .test "vive_txn_poll()"
  | .inr (.inr (.invoke action)) => return .test (match action with
      | .submit => "vive_txn_submit()"
      | .reconcile => "vive_txn_reconcile()"
      | .abandon => "vive_txn_abandon()")
  | .inr (.inr (.finish outcome)) => return .step [s!"vive_txn_finish({outcome == .applied});"] true

private def opLibrary : Standard.Op → Option Library
  | .inl (.system _) => none
  | .inl _ => some .channel
  | .inr (.inl _) => some .publication
  | .inr (.inr _) => some .transaction

private def granted (a : LowLevel.Grants) : Library → Bool
  | .channel => a.ends.tx || a.ends.rx
  | .publication => a.publication
  | .transaction => a.transaction

structure Libraries where
  linked : List Library
  reported : List Library

/-- Grantless operations still link their helpers. Only libraries that own an
    entry grant contribute observations to the host's result. -/
def link (grants : LowLevel.Grants) (ops : List Standard.Op) : Libraries :=
  let reported := Library.all.filter (granted grants)
  let linked := Library.all.filter fun lib => reported.contains lib || ops.any (opLibrary · == some lib)
  ⟨linked, reported⟩

def Libraries.init (libs : Libraries) (grants : LowLevel.Grants) : List String :=
  if libs.linked.contains .channel then [s!"vive_channel_init({grants.ends.tx}, {grants.ends.rx});"] else []

def Libraries.call (libs : Libraries) (target args : String) : String :=
  if libs.linked.contains .channel then s!"vive_channel_call({target}, {args})" else s!"{target}({args})"

def Libraries.fork (libs : Libraries) : String :=
  if libs.linked.contains .channel then "vive_channel_fork"
  else if libs.linked.contains .publication then "vive_blocking_fork" else "vive_fork"

end Vive.Std.Native
