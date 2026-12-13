-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Open

/-! Each step describes both the commit and the intact refusal
    frame. The cursor stores physical positions on either side of
    the gap, and the pending role owns exactly one cursor. -/
namespace ViveProofs.Libraries.Authored.DequeFilter.Plan
open Vive.Core Reference Library Collection
open Ring.Plan (row head len cap item)
def src := arg "read"
def dst := arg "write"
def left := arg "left"
def role (v : Term) (i j k : Scalar) := tuple [v,bits head,bits i,bits j,bits k]
def scan := role row src dst left
def visit := tuple [scan]
def advance (i : Scalar) (done : Scalar → Tree Outcome) : Tree Outcome :=
  .branch (.cmp .eq (i+1) cap) (done 0) (done (i+1))
def remove := Ring.Plan.remove src
def insert := Compacting.Plan.edit .occupy row dst item
def shift := Compacting.Plan.edit .shift row src (bits dst)

def start : Contract := ⟨[Ring.Plan.ring,none],success [none,role row head head len]⟩
def probe : Contract :=
  let before := [some scan.ref,none]
  let no := refuse before
  ⟨before,.branch (.cmp .eq left 0) no <| .branch (.has Ring.Plan.src src)
    (success [scan.ref,Sequence.loan Ring.Plan.src src]) no⟩
def keep : Contract :=
  let before := [some scan]
  let no := refuse before
  let same := advance src fun i => success [role row i i (left-1)]
  let move := advance src fun i => advance dst fun j => success [role shift.revised i j (left-1)]
  ⟨before,.branch (.cmp .eq left 0) no <| .branch (.cmp .eq src dst) same (.branch (.edit shift) move no)⟩
def next : Contract :=
  let before := [some scan,none,none]
  let no := refuse before
  let take := advance src fun i => success [none,tuple [role remove.revised i dst (left-1)],remove.removed]
  ⟨before,.branch (.cmp .eq left 0) no (.branch (.edit remove) take no)⟩
def put : Contract :=
  let before := [some visit,some item,none]
  let fill_ := advance dst fun j => success [none,none,role insert.revised src j left]
  ⟨before,.branch (.edit insert) fill_ (refuse before)⟩
def leave : Contract := ⟨[visit,none],success [none,scan]⟩

def after (e : Input) (i : Scalar) : Scalar :=
  if index e (i+1) = index e cap then 0 else i+1
theorem advanced (e : Input) (i) (done) :
    (advance i done).eval (Question.test e) = (done (after e i)).eval (Question.test e) := by
  simp only [advance,Adapter.Diagram.eval,Laws.eq,decide_eq_true_eq,after]; split <;> rfl
end ViveProofs.Libraries.Authored.DequeFilter.Plan
