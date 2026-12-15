-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Capabilities
import Vive.Core.Native.BorrowedABI
import Vive.Core.Native.Operands
import Vive.Core.Native.ProviderSymbols
import Vive.Std.Native

/-! Admit the same host interface and worker plans for exports and loop reports. -/
namespace Vive.Core

/-- A length-delimited symbol makes private names distinct even for roots with a common prefix. -/
def embeddedPrefix (symbol : String) : String := s!"vv_local_{symbol.length}_{symbol}_"

/-- By-value roots can share a translation unit while retaining private workers. -/
def callablePrefix (symbol : String) (embedded byValue : Bool) : String :=
  if embedded || byValue then embeddedPrefix symbol else "vv_"

private def Native.workerHeader (header : String) (ieee : Bool) : String :=
  s!"#include \"{header}\"\n#include <stdlib.h>\n#include <string.h>" ++
    (if ieee then "\n#include \"ieee.h\"" else "")

/-- Shared preamble for a group of independently rendered workers. -/
def Native.exportHeader (ieee : Bool) : String := Native.workerHeader "vive_core.h" ieee

/-- Layout types include the fields of nested aggregates. Scalar workers
    still validate ranges when they write several results. -/
def Native.Layout.exportHeader (l : Native.Layout) (ieee needsRanges : Bool) : String :=
  let header :=
    if l.types.all Ty.isScalar then
      if needsRanges then "vive_ranges.h" else "vive_words.h"
    else if l.types.any (· matches .slots _ | .destinations _) then "vive_slots.h"
    else if l.types.any (· matches .owner | .cell _ | .buf _ | .compact _) then "vive_buffers.h"
    else "vive_views.h"
  Native.workerHeader header ieee

/-- Worker plans and the admitted host ABI of a callable C export. -/
structure Native.Callable where
  lowering : Native.Lowering
  wrapper : Native.HostABI.Wrapper
  providers : List (String × Native.Provider)
  includes : List String
  runtime : Bool
  fuseResultAdapter : Bool

/-- Prepare workers for the specialized program after checking its foreign grants. -/
def Native.prepareCallable (p : Checked) (proc symbol : String) (embedded byValue : Bool)
    (policy : Loops.PolicyFile := {}) (options : Optimizer.Options := {}) (workspace := false) (binding : Option Native.BorrowedABI.Projection := none)
    (cBinding : Option HostView.C.Binding := none) : Result Native.Callable := do
  let decl ← Native.lookupProc p proc
  let namePrefix := callablePrefix symbol embedded byValue
  let viewABI ← match binding, cBinding with
    | some _, some _ => throw "C host projections and Rust host bindings require separate exports"
    | some _, none => pure HostView.ABI.callbacks
    | none, c => pure (.direct c)
  let copied := binding.isNone && decl.decl.args.head?.any (fun s => s.live && s.ty == .owner)
  let l ← Native.Lowering.prepare p proc namePrefix copied (boundary := .host)
    (policy := policy) (options := options) (viewABI := viewABI) (layoutFor := Native.Layout.callable embedded)
  let admission := Capabilities.checkCallable l.graph
  if copied && !admission.isOk then
    let libs := Vive.Std.Native.link ⟨0, {}, false, false⟩ l.protocolOps
    unless libs.linked.isEmpty do throw s!"word-buffer export cannot call library operations ({String.intercalate ", " (libs.linked.map (·.name))})"
  admission
  Native.HostABI.checkSymbol symbol
  let runtime := copied || l.frames.runtime
  let providers ← Native.checkForeignSymbols l symbol
  let concurrent := Native.Mask.required p
  let wrapper ← match binding with
    | some b => Native.BorrowedABI.render l.toModule decl symbol b concurrent
    | none =>
      Native.HostABI.exportWrapper l.toModule decl symbol {protectCancellation := concurrent, embedded, byValue, workspace}
  Native.HostABI.checkCarriers wrapper.carrierSymbols providers
  let header := if embedded then [] else [l.layout.exportHeader l.fpEnvironment wrapper.needsRanges]
  let header := (if runtime then ["#include \"vive_frame.h\""] else []) ++ header
  let header := if concurrent then header ++ ["#include <pthread.h>"] else header
  let d := decl.decl
  let fuse := !l.frames.banked proc && d.withExitMasks d.args.length fun yes no =>
    d.args.countP (fun s => !s.live && s.ty.isScalar && (yes s.name || no s.name)) > 1
  return ⟨l,wrapper,providers,header,runtime,fuse⟩

end Vive.Core
