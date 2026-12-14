-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Dedup.Compact.Reader
import Vive.Core.Reference.Library.VectorDedup.Owners.Reader
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply
import Vive.Core.Reference.Library.Collection.Delegate

/-! Both compacting passes retain the owner in their sole slot. Only
    the selected worker decides which residents and allocations remain. -/
namespace Vive.Core.Reference.Library.WordVector.Dedup
open Adapter Collection.Dense.Edit

private def state (c : Call) : Env Empty Bool where
  scalar n := nomatch n
  object final := ((if final then c.out else c.args)[0]!).getD (.word 0)
  memory i := if i=0 then c.initial else c.final
  policy := c.policy
  units := c.units

private def single : Pattern Empty (Payload Empty Bool) :=
  ⟨#[.object (.atom false)],true,#[.object (.atom true)],1⟩
private def check (format : Format) (spec : I → Call) (read : ∀ q, Option (Implementation spec p q))
    (fit : ∀ i,single.eval (state (spec i)).structured = spec i) (q : CheckedProc) :
    Option (Implementation (format.returned (flow:=.status) ∘ spec) p q) :=
  let paths : Cases spec Unit Empty (Payload Empty Bool) p := {
    all := [()], covers := fun _ => List.mem_cons_self, classify := fun _ => ()
    world _ x := (state (spec x.val)).structured
    pattern _ := single
    meaning _ x := fit x.val
    reader b := {
      worker := Collection.Delegate.service 0 single (·.val) (fun _ => Nat.le_refl _)
        (fun x => (fit x.val).symm) read
      primitive := structured? (fun x : Sample (fun _ : I => ()) b => state (spec x.val)) }}
  format.read? (flow:=.status) paths (fun _ _ => ⟨_,rfl⟩) q

def words? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (f : Format) :=
  check f spec (Compact.read? p) (fun _ => rfl) proc
def owners? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (f : Format) :=
  check f VectorDedup.Owners.spec (VectorDedup.Owners.read? p) (fun _ => rfl) proc

end Vive.Core.Reference.Library.WordVector.Dedup
