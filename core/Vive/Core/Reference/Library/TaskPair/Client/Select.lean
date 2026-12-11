-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Client.Spec

/-! Select each call with its actual operand cells and
    both continuations, including each branch of the
    matches over the two tagged outcomes. -/
namespace Vive.Core.Reference.Library.TaskPair.Client

open Dialogue (Cells)
open Interleaving.CallTree (boundary linear)
open Dialogue.Stages

structure Return (f : Methods p) (q : CheckedProc) (point : Point) (values : Cells) where
  release : Call (boundary p) q point f.release.name (available 1)
  done_ : Finish (boundary p) q (release.next true unused) true values

def return? (f : Methods p) (q : CheckedProc) (point : Point) (values : Cells) : Option (Return f q point values) := do
  let release ← call? (boundary p) q point f.release.name (available 1)
  let done_ ← finish? (boundary p) q (release.next true unused) true values
  return ⟨release,done_.down⟩

structure Plan (p : Checked) (q : CheckedProc) where
  methods : Methods p
  extra : UInt64
  clear : VacantLocals q q.decl.locals.length
  straight : linear p q
  opened : Call (boundary p) q (first q (input 0)) methods.create.name unused
  refused : Finish (boundary p) q (opened.next false unused) false (input 1)
  both : Call (boundary p) q (opened.next true (available 0)) methods.call.name (pairArgs 0)
  result : ∀ ran ok, Return methods q (both.next ran ((methods.values extra).reply ran ok)) ((methods.values extra).out ran ok)

abbrev Plan.values (s : Plan p q) := s.methods.values s.extra

def select? (p : Checked) (q : CheckedProc) (caller : Caller p q := {}) : Option (Plan p q) := do
  let f ← methods? caller
  let extra ← q.code.toList.findSome? fun ins => match ins with
    | .step (.bin .add _ _ (.lit v)) .. => some v
    | _ => none
  if ok : VacantLocals q q.decl.locals.length ∧ linear p q then
    let bp := boundary p
    let start ← call? bp q (first q (input 0)) f.create.name unused
    let refused ← finish? bp q (start.next false unused) false (input 1)
    let visit ← call? bp q (start.next true (available 0)) f.call.name (pairArgs 0)
    let values := f.values extra
    let endpoint := fun yes hit => return? f q (visit.next yes (values.reply yes hit)) (values.out yes hit)
    let no ← endpoint false false
    let yes ← endpoint true true
    let err ← endpoint true false
    return ⟨f,extra,ok.1,ok.2,start,refused.down,visit,fun | false,_ => no | true,true => yes | true,false => err⟩
  none

end Vive.Core.Reference.Library.TaskPair.Client
