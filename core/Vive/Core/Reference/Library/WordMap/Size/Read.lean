-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Size.Reader
import Vive.Core.Reference.Library.Adapter.Cases

/-! Check both resize exits. On refusal the original table is still live. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Size

open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] {q : Operation} {s : Status}

private def map (b : Bool) : Slot := (Payload.tuple [.atom b,.word (.ref (mark b))]).symbol
private def frame (q : Operation) (b : Bool) : Frame :=
  if q = .fit then #[map b] else #[map b,.word (.ref .arg)]
private def mem (s : Status) := if s.moves then 1 else 0

private theorem physical (x : Sample q s K) :
    (env x).value (map s.moves) = some (x.val.outcome.table.owner x.val.read) ∧ (env x).memory (mem s) = x.val.outcome.mem := by
  cases h : s.moves
  · obtain ⟨t,m⟩ := x.val.stable ((moves x).symm.trans h)
    rw [t,m,mem,h]
    exact ⟨rfl,rfl⟩
  · rw [mem,h]; exact ⟨rfl,rfl⟩

def spec (r : Request q K) : Call :=
  let slots (t : Table K) := if q = .fit then #[some (t.owner r.read)] else #[some (t.owner r.read),word r.argument]
  ⟨slots r.table,r.mem,r.policy,r.units,r.outcome.ok,slots r.outcome.table,r.outcome.mem⟩

def paths [Home.Select K] [DecidableEq Instr] (p : Checked) (q : Operation) : Cases (spec (K:=K) (q:=q)) Status Mark (Payload Mark Bool) p where
  all := Status.all
  covers := Status.covers
  classify := Request.status
  world _ := env
  pattern s := ⟨frame q false,s.ok q,frame q s.moves,mem s⟩
  meaning s x := by
    unfold spec
    simp only [Pattern.eval,ok x,(physical x).2]
    rw [←(physical x).1]
    cases q <;> rfl
  reader := reader p q

end Size

end Vive.Core.Reference.Library.WordMap
