-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Write.Read

namespace Vive.Core.Reference.Library.WordMap.Write.Growth
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] (pack : Pack K)

def args (data : Pair K → List Value) (t : Table K) (k : K) :=
  #[some (t.backing data),word (mask t.width),word (t.cursor k).toUInt64,word (KeyForm.hash k)]

def spec (r : Request K) : Call :=
  let data := pack r.read
  ⟨args data r.table r.key,r.mem,r.policy,r.units,r.allocation.ok,args data r.next r.key,r.allocation.mem⟩

def pattern (s : Case) : Pattern Mark Part :=
  ⟨#[store .original,reg .mask,reg .pos,reg .hash],s.ok,
   #[store (ready s),reg (mark s),reg (if s=.grown then .dest else .pos),reg .hash],mem s⟩

theorem meaning (x : Write.Sample s K) :
    (pattern s).eval (env pack x)=spec pack x.r := by
  unfold spec
  rw [x.ok]
  by_cases move : s.moves = true
  · cases s <;> try contradiction
    · have stayed : x.r.next=x.r.table := Rehash.unchanged x.ok
      change (⟨_,_,_,_,false,#[some (x.r.next.backing (pack x.r.read)),word (mask x.r.next.width),
        word (x.r.table.cursor x.r.key).toUInt64,word (KeyForm.hash x.r.key)],_⟩ : Call)=_
      rw [stayed];rfl
    · rfl
  · obtain ⟨stayed,old⟩ := x.stayed (Bool.eq_false_iff.mpr move)
    rw [stayed,old]
    cases s <;> first | contradiction | rfl

def reserve? [Home.Select K] [DecidableEq Instr] (s : Case) (p : Checked) (q : CheckedProc) :
    Option (Implementation (fun x : Write.Sample s K => spec pack x.r) p q) := do
  let pat := pattern s
  let c ← (reader pack p s).check q pat.args pat.out pat.ok (final:=pat.final)
  return ⟨c.cost,fun x => by
    rw [←meaning pack x]
    exact c.executes x⟩
end Vive.Core.Reference.Library.WordMap.Write.Growth
