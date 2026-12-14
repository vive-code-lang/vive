-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.BytesHash.Read
import Vive.Core.Reference.Library.PackedKey.BytesMatch.Read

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

private def forward (name : String) (actuals : List Nat) : List Instr :=
  [.step (.call name [] actuals []) 1 2,.ret true,.ret false]

variable {p : Checked} {q : CheckedProc}

private theorem transmits {I : Type} {spec : I → Call} (sub : Worker p (Implementation spec p)) (c : Body q (forward sub.name args) 0)
    (input output : Slots) (x : I) (call : spec x = ⟨before_,m,policy,units,true,after_,m⟩)
    (pass : (args.map (input[·]!)).toArray=before_) (width : args.length≤after_.size)
    (receive : restoreArgs input args after_=output) :
    Returns p policy (sub.cert.cost.bound units+2) (frame q input) m true output m := by
  have rest : Returns p policy 1 ⟨q,1,output⟩ m true output m :=
    ⟨_,ret (c.site 1),by simp [Prefix]⟩
  have e := sub.cert.executes x
  rw [call] at e
  rw [frame,entry_vacant_locals c.vacant,Array.replicate_zero,Array.append_empty]
  exact sub.call (c.site 0) pass e width receive rest

def hash? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation hash p q) := do
  let sub ← Worker.find? p q 0 (BytesHash.certify? p)
  let c ← body? q (forward sub.name [1,2]) 0
  return ⟨sub.cert.cost.next.next,fun x => by
    rw [Cost.next_bound,Cost.next_bound]
    exact transmits sub c.down (hash x).args (hash x).out x rfl rfl (Nat.le_refl _) rfl⟩

def equal? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation equal p q) := do
  let sub ← Worker.find? p q 0 (BytesMatch.certify? p)
  let c ← body? q (forward sub.name [2,1,3]) 0
  return ⟨sub.cert.cost.next.next,fun x => by
    rw [Cost.next_bound,Cost.next_bound]
    exact transmits sub c.down (equal x).args (equal x).out x rfl rfl (Nat.le_refl _) rfl⟩

end Vive.Core.Reference.Library.PackedKey.Policy
