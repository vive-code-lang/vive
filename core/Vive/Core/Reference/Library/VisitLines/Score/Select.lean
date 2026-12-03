-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Score.Survey
import Vive.Core.Reference.Library.VisitLines.Provider

/-! Check the public caller's captures and both post-call
    branches. The linked target is the one named in the
    concrete foreign declaration, including the closure
    forwarding body and its worker. -/
namespace Vive.Core.Reference.Library.VisitLines.Score

abbrev Root (c : Config) (p : Checked) (q : CheckedProc) :=
  Transfer.Exchange (env c none) p q symbol request (params c) (received c) id final_

structure Plan (src : Program) (p : Checked) (q : CheckedProc) where
  config : Config
  root : Root config p q
  binding : Binding src p root.visit.call.callee.decl
  callback : Handler config p binding.proc

def selectAt? (src : Program) (p : Checked) (q : CheckedProc) (c : Config) : Option (Plan src p q) := do
  let root ← Transfer.exchange? (reader p c none) q symbol request (params c) (received c) id final_
  let binding ← VisitLines.bind? src p root.visit.call.callee
  let callback ← handler? c p binding.proc
  return ⟨c,root,binding,callback⟩

def candidates (p : Checked) (q : CheckedProc) : List Config :=
  let starts := q.code.toList.filterMap (fun ins => match ins with | .step (.set _ (.lit v)) .. => some v | _ => none)
  let steps := p.procs.flatMap fun body => body.code.toList.filterMap (fun ins => match ins with
    | .step (.bin .add _ _ (.lit v)) .. => some v
    | _ => none)
  starts.eraseDups.flatMap fun first => steps.eraseDups.flatMap fun step => [Config.mk false first step,Config.mk true first step]

def select? (src : Program) (p : Checked) (q : CheckedProc) : Option (Plan src p q) := do
  guard (q.code.any (fun ins => match ins with
    | .step (.call name ..) .. => (p.findProc? name).any (·.decl.foreignSymbol == some symbol)
    | _ => false))
  (candidates p q).findSome? (selectAt? src p q)

end Vive.Core.Reference.Library.VisitLines.Score
