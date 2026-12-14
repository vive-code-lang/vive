-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Read

namespace Vive.Core.Reference.Library.WordMap.Write.Install
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]

def args (r : Request K) :=
  #[some (r.table.storage r.read),word (mask r.table.width),word (r.table.cursor r.key).toUInt64,
    word (KeyForm.hash r.key),some (KeyForm.stored r.query),some r.proposal]

def spec (r : Request K) : Call :=
  let ok := r.allocation.ok
  let t := r.final .copyOrInsert
  let out := if ok then
      #[some (t.storage r.read),word (mask t.width),word (r.next.cursor r.key).toUInt64,none,none,none]
    else args r
  ⟨args r,r.mem,r.policy,r.units,ok,out,r.allocation.mem⟩

private def input : Frame := #[store .original,reg .mask,reg .pos,reg .hash,store .query,store .proposal]
private def pattern (s : Case) : Pattern Mark Part :=
  let pos := reg (if s=.grown then .dest else .pos)
  let out := if s.ok then #[store .written,reg (mark s),pos,.vacant,.vacant,.vacant]
    else #[store (ready s),reg (mark s),pos,reg .hash,store .query,store .proposal]
  ⟨input,s.ok,out,mem s⟩

private theorem meaning (x : Write.Sample s K) (fresh : s≠.hit) :
    (pattern s).eval (env x)=spec x.r := by
  have written (yes : s.ok) : x.r.final .copyOrInsert=x.r.written := by
    rw [Request.final,x.writes,if_pos]
    simp [Case.writes,yes,fresh]
  have width : x.r.written.width=x.r.next.width := by simp [Request.written,Request.next]
  unfold spec
  dsimp only
  rw [x.ok]
  cases s
  · contradiction
  · rw [written rfl,width,(x.stayed rfl).1,(x.stayed rfl).2];rfl
  · rw [(x.stayed rfl).2];rfl
  · have stayed : x.r.next=x.r.table := Rehash.unchanged x.ok
    change (⟨_,_,_,_,false,#[some (x.r.next.storage x.r.read),word (mask x.r.next.width),_,_,_,_],_⟩ : Call)=_
    rw [stayed];rfl
  · rw [written rfl,width];rfl

def certify? [Home.Select K] [QueryKey.Reader K] [DecidableEq Instr] (s : Case) (fresh : s≠.hit)
    (p : Checked) (q : CheckedProc) : Option (Implementation (fun x : Write.Sample s K => spec x.r) p q) := do
  let pat := pattern s
  let reader := (paths (K:=K) p .tryInsert).reader s
  let c ← reader.check q pat.args pat.out pat.ok (final:=pat.final)
  return ⟨c.cost,fun x => by rw [←meaning x fresh];exact c.executes x⟩

end Vive.Core.Reference.Library.WordMap.Write.Install
