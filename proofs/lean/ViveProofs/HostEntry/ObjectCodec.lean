-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.ByteOrigins
import Vive.Core.Reference.ObjectCodec

namespace ViveProofs.HostEntry
open Vive.Core Reference Interleaving
local instance : ByteOrigin.Measure := ByteOrigin.Measure.bytes

/-- The codec describes the same graph and argument frame as the
    public byte runner, including its assembly fallback selection. -/
structure ObjectEntry (p : Checked) (name : String) where
  host : ByteEntry p name
  formats : ObjectCodec.formats host.graph

def certifyObjects (p : Checked) (name : String) : Result (ObjectEntry p name) := do
  let host ← certifyPhysical p name
  let layouts ← (ObjectCodec.checkFormats host.graph).mapError reprStr
  return ⟨host, layouts.down⟩

theorem ObjectEntry.plan (entry : ObjectEntry p name) : ObjectCodec.Plan entry.host.graph :=
  ⟨entry.host.plan, entry.formats⟩

theorem ObjectEntry.serial (entry : ObjectEntry p name) (forms : RecordForms p.records)
    (bound : Initial entry.host.graph entry.host.proc.decl xs args m) (replies : ByteOrigin.Replies entry.host.graph oracle)
    (run : Provider.Prefix entry.host.graph policy oracle entry.host.proc args m before f ks n after) :
    ObjectCodec.Current entry.host.graph f n :=
  entry.plan.current (entry.host.serialSpans forms bound replies run).1

theorem ObjectEntry.worker {w : Scheduler.World} (entry : ObjectEntry p name) (forms : RecordForms p.records)
    (bound : Initial entry.host.graph entry.host.proc.decl xs args w.memory)
    (run : Schedule.run entry.host.graph cfg policy (Interleaving.Execution.start entry.host.proc args banks) w ticks = .ok (task,v))
    (selected : Hosted.focus path task = some activation) :
    ObjectCodec.Current entry.host.graph activation.frame v.memory :=
  entry.plan.worker (entry.host.schedule forms bound run) selected

end ViveProofs.HostEntry
