-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Entries
import Vive.Core.Optimize.ZeroConstruction
import Vive.Core.Parallel.Site
import Vive.Core.ScalarInputs.WordActual

/-! Index incoming sites once. A public entry or a resident worker
    can receive inputs that the visible call sites do not supply. -/
namespace Vive.Core.ContextCalls

structure Site where
  caller : CheckedProc
  firstLocal : Nat
  literals : Thunk (Std.HashMap Nat UInt64)
  pc : Nat
  args? : Option (List SSA.Binding)

/-- Collect candidate sites before determining their literal contexts.
    Later planning may exhaust its work allowance after the first target. -/
structure CallIndex where
  order : Array String := #[]
  sites : Std.HashMap String (List Site) := {}

def CallIndex.build (callers : List CheckedProc) (candidate : String → Bool) : CallIndex := Id.run do
  let mut order := #[]
  let mut sites : Std.HashMap String (List Site) := {}
  for p in callers do
    let arms := if Parallel.hasGate p then Parallel.workerCalls p else {}
    let firstLocal := p.decl.args.length
    let literals := Thunk.mk fun _ => ScalarInputs.literalActuals p
    for h : pc in [:p.graph.sites.size] do
      let .step (.call name types args _) .. := p.graph.sites[pc].instruction | continue
      unless candidate name do continue
      let site := Site.mk p firstLocal literals pc (if !arms.contains pc && types.isEmpty then some args else none)
      let prior := sites.getD name []
      if prior.isEmpty then order := order.push name
      sites := sites.insert name (site :: prior)
  return ⟨order,sites⟩

def CallIndex.forRoot (g : Checked) (root : String)
    (byName : Std.HashMap String CheckedProc := g.proceduresByName) : CallIndex :=
  let pinned := g.procs.foldl (fun (names : Std.HashSet String) p =>
    if Parallel.hasGate p then names.insert p.decl.name else names) (Std.HashSet.ofList (g.openEntries root))
  -- A resident edit lends the row directly under the checked worker's
  -- name. A renamed clone would lower the take and restore operations.
  let pinned := g.residentEdits.foldl (fun names edit => names.insert edit.1) pinned
  .build g.procs fun name => !pinned.contains name && byName[name]?.any fun q =>
    !q.decl.isMethod && q.decl.nativeLeaf.isNone && !q.decl.cold

abbrev ZeroInputs := Std.HashMap String (Std.HashSet Nat)

/-- Intersect all incoming calls to closed workers. A forwarded operand
    needs an already established value, so a cycle cannot prove itself. -/
def zeroInputs (g : Checked) (root : String) : ZeroInputs := Id.run do
  let mut zeros : ZeroInputs := {}
  for q in g.procs do
    let built := ZeroConstruction.sites q
    if !built.isEmpty then zeros := zeros.insert q.decl.name built
  if zeros.isEmpty then return {}
  let calls := CallIndex.forRoot g root
  let mut shared : ZeroInputs := {}
  for name in calls.order do
    let mut common : Option (Std.HashSet Nat) := none
    for site in calls.sites.getD name [] do
      let owner := site.caller.decl.name
      let made := zeros.getD owner {}
      let passed := shared.getD owner {}
      let mut agree : Std.HashSet Nat := {}
      for (a,i) in (site.args?.getD []).zipIdx do
        if common.any (!·.contains i) then continue
        let known : Bool := match a.input? with
          | some (.result pc src true) => made.contains pc && match site.caller.code[pc]! with
            | .step (.pack dst _) .. | .step (.object (.fill dst ..)) .. => src == dst
            | _ => false
          | some (.input j) => passed.contains j
          | _ => false
        if known then agree := agree.insert i
      common := some agree
      if agree.isEmpty then break
    if let some set := common then
      if !set.isEmpty then shared := shared.insert name set
  return shared

end Vive.Core.ContextCalls
