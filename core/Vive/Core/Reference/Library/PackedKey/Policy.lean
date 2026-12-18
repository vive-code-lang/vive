-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesHash.Read
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Read
import Vive.Core.Reference.Library.ByteProbe.Forward

/-! The byte-query instance passes a borrowed byte view to the
    digest reader and the resident key to its equality reader. -/
namespace Vive.Core.Reference.Library.PackedKey.Policy
open Machine Adapter

def value := Value.record []
def loan := some (.reference value : Value)
def hashed (q : Query) (hash : Option Value) := #[loan,Bytes.view q.view,hash]
def matched (x : BytesMatch.Input) (answer : Option Value) :=
  #[loan,Bytes.view x.r.view,some (ContentKey.view x.k),answer]
def hash (r : Query) : Call :=
  {BytesHash.spec r with args:=hashed r none,out:=hashed r (word (ContentKey.digest r.key))}
def equal (x : BytesMatch.Input) : Call :=
  {BytesMatch.spec x with args:=matched x none,out:=matched x (word x.value)}

def hash? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation hash p q) := do
  let sub ← Worker.find? p q 0 (BytesHash.certify? p)
  let c ← body? q (ByteProbe.callCode sub.name [1,2]) 0
  return ⟨sub.cert.cost.next.next,fun x => by
    rw [Cost.next_bound,Cost.next_bound]
    exact ByteProbe.transmits sub c.down (hash x).args (hash x).out x rfl rfl (Nat.le_refl _) rfl⟩

private def equalCode (name : String) : List Instr :=
  [.step (.call name [] [2,1,4] []) 1 3, .step (.scalar 3 (.wordOfBool 4)) 2 2, .ret true, .ret false]

def equal? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation equal p q) := do
  let sub ← Worker.find? p q 0 (BytesMatch.certify? p)
  let c ← body? q (equalCode sub.name) 1
  return ⟨sub.cert.cost.next.next.next,fun x => by
    rw [Cost.next_bound,Cost.next_bound,Cost.next_bound]
    let mid := matched x none ++ #[word x.value]
    let done := matched x (word x.value) ++ #[word x.value]
    have cast : runOp x.r.policy mid x.r.mem (.scalar 3 (.wordOfBool 4))=.ok ⟨true,done,x.r.mem⟩ := rfl
    have rest : Returns p x.r.policy 2 ⟨q,1,mid⟩ x.r.mem true (equal x).out x.r.mem :=
      ⟨done,(step (c.down.site 1) cast).trans (ret (c.down.site 2)),rfl⟩
    unfold Call.runs
    rw [frame,entry_vacant_locals c.down.vacant]
    exact sub.call (fuel := 2) (c.down.site 0) rfl (sub.cert.executes x) (Nat.le_refl _) rfl rest⟩

end Vive.Core.Reference.Library.PackedKey.Policy
