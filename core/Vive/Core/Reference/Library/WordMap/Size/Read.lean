-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Size.Reader
import Vive.Core.Reference.Library.Adapter.Cases

/-! Public resize operations publish a tagged scalar result, retaining
    the map and the argument snapshot even on refusal. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Size

open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] {q : Operation} {s : Status}

private def map (b : Bool) : Slot := (Payload.tuple [.atom b,.word (.ref (mark b))]).symbol
private def frame (q : Operation) (m tag out : Slot) : Frame :=
  if q = .fit then #[m,tag,out] else #[m,.word (.ref .arg),tag,out]

private def input (q : Operation) := frame q (map false) .vacant .vacant
private def out (q : Operation) (s : Status) :=
  frame q (map s.moves) (.word (.lit (if s.ok q then 0 else 1))) (.word (.lit 0))
private def mem (s : Status) := if s.moves then 1 else 0

private theorem args (x : Sample q s K) : (env x).slots (input q) = x.val.args := by
  cases q <;> rfl

private theorem physical (x : Sample q s K) :
    (env x).value (map s.moves) = some (x.val.outcome.table.owner x.val.read) ∧ (env x).memory (mem s) = x.val.outcome.mem := by
  cases h : s.moves
  · obtain ⟨t,m⟩ := x.val.stable ((moves x).symm.trans h)
    rw [t,m,mem,h]
    exact ⟨rfl,rfl⟩
  · rw [mem,h]; exact ⟨rfl,rfl⟩

private theorem result (x : Sample q s K) : (env x).slots (out q s) = x.val.output := by
  have same := (physical x).1
  unfold out frame Request.output
  rw [ok x]
  split <;> rw [←same] <;> rfl

def spec (r : Request q K) : Call := ⟨r.args,r.mem,r.policy,r.units,true,r.output,r.outcome.mem⟩

def paths [Home.Select K] [DecidableEq Instr] (p : Checked) (q : Operation) : Cases (spec (K:=K) (q:=q)) Status Mark (Payload Mark Bool) p where
  all := Status.all
  covers := Status.covers
  classify := Request.status
  world _ := env
  pattern s := ⟨input q,true,out q s,mem s⟩
  meaning _ x := by simp only [Pattern.eval,args,result,(physical x).2]; rfl
  reader := reader p q

end Size

end Vive.Core.Reference.Library.WordMap
