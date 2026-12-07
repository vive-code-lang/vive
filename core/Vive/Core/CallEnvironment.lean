-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation
import Vive.Core.Parallel.Site
import Vive.Core.Check.Sharing.Banks

namespace Vive.Core.CallEnvironment

/-- Per-instruction ABI requirements, before propagation to callers. -/
@[inline] def instructionFlag (arity : Nat) : Instr → Nat
  | .step op .. => if BankEffects.needsBank arity true true op then 1 else match op with
    | .bank _ | .choice | .protocol _ => 8
    -- Bit 1 requires a deterministic FP environment. Ambient leaves
    -- observe the caller's controls and retain their own origin grants.
    | .scalar _ scalar => if scalar.arithmetic then 2 else 0
    | _ => 0
  | _ => 0

@[inline] def providerFlags : Option NativeLeaf → Nat
  | none => 0
  | some leaf =>
    let clobbersFP := if leaf.clobbersFP then 16 else 0
    match leaf with
    | .linked w => (if w.banks then 1 else 0) ||| (if w.fp then 2 else 0) ||| (if w.parallel then 4 else 0) ||| clobbersFP
    | _ => clobbersFP

def localFlags (q : CheckedProc) : Nat :=
  let parallel := if Parallel.hasGate q || q.decl.threadSafeForeign then 4 else 0
  let arity := q.decl.args.length
  q.code.foldl (fun mask ins =>
    let flag := instructionFlag arity ins
    if flag == 0 then mask else mask ||| flag) (parallel ||| providerFlags q.decl.nativeLeaf)

/-- Without methods the same callees apply for every choice of arguments.
    Otherwise use the instances reached from the concrete entries. -/
def lenders (p : Checked) (instances : List ProcInstance) : List ProcInstance :=
  let drivers := p.procs.filterMap fun q =>
    if q.decl.foreignMode.lendsControls then some q.decl.name else none
  if drivers.isEmpty || p.methods.isEmpty then drivers.map (ProcInstance.mk · []) else
    let names := Std.HashSet.ofList drivers
    instances.filter fun i => names.contains i.name

/-- Share local requirements with package publication. At admission, follow
    type arguments to the selected methods. All drivers share one traversal
    and inspect each distinct body once. -/
def checkCallbacks (p : Checked) (instances : List ProcInstance) : Result Unit := do
  let roots := lenders p instances
  if roots.isEmpty then return
  let callees := p.indexedCallees p.proceduresByName
  let targets ← roots.mapM callees
  let visited ← Analysis.Reachable.foldFromRoots targets.flatten id callees
    (fun (uses : Std.HashSet String) i => uses.insert i.name) {}
  p.procs.forM fun q => do
    if visited.value.contains q.decl.name then
      let flags := localFlags q
      -- Deterministic arithmetic, a parallel region or an opaque provider.
      if flags.testBit 1 || flags.testBit 2 || flags.testBit 4 then
        throw s!"{q.decl.location}: callback body {q.decl.name} requires independent floating-point controls"

end Vive.Core.CallEnvironment
