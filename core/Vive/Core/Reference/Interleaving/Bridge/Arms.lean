-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Runnable.Reader
import Vive.Core.Reference.Interleaving.Unwind
import Vive.Core.Reference.Interleaving.Authority.Check

/-! Classify a dispatch that has a frame-local arm. The checked
    scope supplies argument and continuation types. The arm check
    includes its transitively reachable procedures. -/
namespace Vive.Core.Reference.Interleaving.Bridge.Arms

open FrameOccupancy.Composition (callees)
open Vive.Analysis.Reachable (reachableFromRoots)

def plain : Op → Bool
  | .boolEq .. | .scalar .. | .set .. | .countZeros .. | .bin .. | .divmod .. | .cmp .. | .lookup .. | .select ..
  | .move .. | .inject .. | .caseOf .. | .openWindow .. | .pack .. | .unpack .. | .store .. | .load ..
  | .octetLoad .. | .octetFind .. | .openSpan .. | .openSlice .. | .borrow .. | .borrowCell .. | .clear ..
  | .endLoans .. | .len .. | .capacity ..
  | .compactOpen .. | .compactClose .. | .compactNext .. | .compactNextBack .. | .compactKeep .. | .compactLast ..
  | .put .. | .take .. | .exchange .. | .swap .. | .reverseRange .. | .copyWithin .. | .extendWithin ..
  | .fillRange .. | .copyFromSlice .. | .appendSlice .. | .sfind .. | .smask .. | .scap .. | .slen .. | .shas .. | .sput ..
  | .exchangeField .. | .stake .. | .srotate .. | .smoveWithin .. | .smove .. => true
  | _ => false

def bodies (p : Checked) (name : String) : Result (List CheckedProc) := do
  let names ← reachableFromRoots [name] (callees p)
  return names.filterMap p.findProc?

def part (arms : List CheckedProc) (mode : Instr → Bool) := arms.all fun q => q.code.all mode

def eachGate (p : Checked) (ok : Parallel.Site → Bool) := p.procs.all fun q =>
  Analysis.Indexed.allArray q.code fun pc ins =>
    match ins with
    | .step .joinStart .. => (Parallel.site q pc).toOption.all ok
    | _ => true

def direct : Instr → Bool
  | .jump .. | .ret .. => true
  | .step op .. => Arms.plain op
  | .fault => false

def localOnly : Instr → Bool
  | .step .choice .. => true
  | ins => direct ins

def isolated (p : Checked) : Instr → Bool
  | .step (.call name _ _ []) .. => (Machine.findProc p name).toOption.any (·.decl.locals.isEmpty)
  | i => localOnly i

def plausible (p : Checked) (name : String) := (bodies p name).toOption.any (part · (isolated p))

def profile (p : Checked) := eachGate p fun site => plausible p site.left.name || plausible p site.right.name

structure Certificate (source : Program) (p : Checked) (name : String) where
  scope : Hosted.Unwind source p name
  runnable : Runnable.Certificate source p scope.proc scope.frame.names
  closed : p.procs.all (·.decl.nativeLeaf.isNone)
  compatible : profile p

def certify (source : Program) (p : Checked) (name : String) : Result (Certificate source p name) := do
  if profile : profile p then
    if closed : p.procs.all (·.decl.nativeLeaf.isNone) then
      let frame ← (FrameOccupancy.Composition.certifySupplied source p name).mapError reprStr
      let scope ← (Hosted.unwind frame).mapError reprStr
      let authority ← (Authority.certify p).mapError reprStr
      let run ← (Runnable.certify source p name scope.proc scope.frame.names scope.resolved authority).mapError reprStr
      return ⟨scope,run,closed,profile⟩
    throw "the graph has native providers"
  throw "a dispatch requires a commutation proof for both arms"

end Vive.Core.Reference.Interleaving.Bridge.Arms
