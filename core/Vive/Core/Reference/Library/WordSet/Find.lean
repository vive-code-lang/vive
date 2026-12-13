-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetProbe.Reader
import Vive.Core.Reference.Library.WordSet.Lookup

/-! Word comparison reads both loaned scalars. In a valid word set
    the search visits no more slots than the high water mark. -/
namespace Vive.Core.Reference.Library.WordSet.Find
open Adapter

private def keys : SetProbe.Keys UInt64 := ⟨Value.word,(· == ·),hash,fun _ => 0⟩
private def same (x : SetProbe.Pair UInt64) := x.item == x.key
private def env (b : Bool) (x : Sample same b) : Env Bool Unit where
  scalar key := if key then x.val.key else x.val.item
  object _ := .word 0
  memory _ := x.val.mem
  policy := x.val.policy
private def pair (vote : UInt64) : Structured Bool Unit :=
  #[.object (.ref (.word (.ref false))),.object (.ref (.word (.ref true))),.word (.lit vote)]
private def pat (b : Bool) : Pattern Bool (Payload Bool Unit) :=
  ⟨pair 1,true,pair (if b then 1 else 0),0⟩
private theorem means (b : Bool) (x : Sample same b) :
    (pat b).eval (World.structured (env b) x)=SetProbe.comparison keys x.val := by
  unfold SetProbe.comparison
  rw [show keys.same x.val.item x.val.key=b from x.property];rfl
private def tests (p : Checked) : Cases (SetProbe.comparison keys) Bool Bool (Payload Bool Unit) p :=
  ⟨[false,true],by decide,same,fun b => World.structured (env b),pat,means,fun vote =>
    {primitive:=structured? (env vote),compare:=fun op a b => match op,a,b with
      | .eq,.ref false,.ref true => some ⟨vote,fun x => x.property⟩
      | _,_,_ => none}⟩

private def probe (r : Request) : SetProbe.Query keys where
  dir := r.t.dir
  fits := r.valid.fits
  count := r.t.len
  cells := r.t.row.cells
  key := r.key
  get := r.t.get
  nodes := r.nodes
  walk := r.valid.paths.walk _
  slot := by
    intro i h
    have lt := Nat.lt_of_lt_of_le (r.valid.index h) r.valid.extent
    refine ⟨lt,?_⟩
    rw [r.t.row.read i lt,r.valid.cell h];rfl
  mem := r.mem
  policy := r.policy

def args (r : Request) := SetProbe.args (probe r)
abbrev argIndex := SetProbe.argIndex
def loan (r : Request) := SetProbe.loan (probe r)
def spec (r : Request) := {SetProbe.spec (probe r) with units:=r.t.top}

private theorem bound (r : Request) : (probe r).work ≤ r.t.top := by
  change 0+(1+0)*(locate r.t r.key).before.length≤r.t.top
  have len : (r.t.chain r.key).length ≤ r.t.top := r.valid.steps _
  rw [divided,List.length_append] at len
  omega

abbrev Worker (p : Checked) (q : CheckedProc) := Implementation spec p q
def raw? (p : Checked) (q : CheckedProc) : Option (Worker p q) := do
  let c ← SetProbe.certify? (tests p).certify? q
  return ⟨c.cost,fun r => (c.executes (probe r)).extend (c.cost.mono (bound r))⟩

end Vive.Core.Reference.Library.WordSet.Find
