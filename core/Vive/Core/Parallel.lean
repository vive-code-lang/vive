-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects
import Vive.Core.Requirements.Graph
import Vive.Core.Parallel.Site

namespace Vive.Core.Parallel

open Vive.Core.Requirements (Use)

/-- Worker effects and frame origins decide which arguments must cross a worker
    boundary. Generic calls propagate these predicates through the common graph. -/
def requirements (p : Checked) (q : CheckedProc)
    : Result (List Use) := do
  let mut uses := []
  if q.decl.foreignMode == .transport then
    for a in q.decl.args do
      if let .buf t := a.ty then
        uses := ⟨.property .mobile t, q.decl.location, .direct "transported element", none⟩ :: uses
  if q.decl.deadlockFree then
    let self := Requirements.Application.mk q.decl.name (q.decl.params.map Ty.var)
    uses := ⟨.restricted self .deadlockFree,q.decl.location,.direct "deadlock_free",none⟩ :: uses
  for line in q.decl.body, pc in [:q.code.size] do
    if let some limit := line.effectLimit then
      if let .step (.call n types ..) .. := q.code[pc]! then
        uses := ⟨.restricted ⟨n,types⟩ (.allows limit),line.location,.direct "restricted call",none⟩ :: uses
    if line.isolatedCall then
      if let .step (.call n types ..) .. := q.code[pc]! then
        uses := ⟨.isolated ⟨n,types⟩, line.location, .direct "isolated call", none⟩ :: uses
  for pc in Parallel.gates q do
    let location := q.decl.body[pc]!.location
    let s ← (Parallel.site q pc).mapError fun e => s!"{location}: {e}"
    for arm in [s.left, s.right] do
      let some worker := p.findProc? arm.name | throw s!"{location}: unknown parallel worker '{arm.name}'"
      uses := ⟨.workerSafe ⟨arm.name,arm.types⟩, location, .direct "parallel worker", none⟩ :: uses
      for i in arm.slots, formal in worker.decl.args do
        let a := q.decl.slots[i]!
        if let .ref (.destinations t) := a.ty then
          uses := ⟨.property .mobile t, location, .direct s!"parallel destination '{a.name}'", none⟩ :: uses
          continue
        if (i < q.decl.args.length || (a.byteSource matches some (.input _))) && a.live then
          if a.ty.isMemoryView || a.ty.isTypedView then continue
        if formal.live && formal.origins.isNone then
          let element := match a.ty with | .ref t | .slice t => some t | _ => none
          if let some t := element then
            uses := ⟨.property .sharedElement t, location, .direct s!"parallel slot '{a.name}'", none⟩ :: uses
            continue
        uses := ⟨.property .mobile a.ty, location, .direct s!"parallel slot '{a.name}'", none⟩ :: uses
  return uses.reverse

end Vive.Core.Parallel
