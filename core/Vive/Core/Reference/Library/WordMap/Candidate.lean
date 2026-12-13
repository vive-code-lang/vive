-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapProbe
import Vive.Core.Reference.Library.WordMap.Home
import Vive.Core.Reference.Library.WordMap.Physical

/-! Follow a word probe to its first empty or matching bucket.
    The digest identifies a word uniquely, so every earlier occupied
    bucket advances the cursor without a key comparison. Each physical
    bucket carries an arbitrary payload selected by its pair. -/
namespace Vive.Core.Reference.Library.WordMap.Candidate
open Machine
variable {t : Table} {k : UInt64} {read : Pair → Value}

private def hashCode : List Instr :=
  [.step (.scalar 2 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.bin .mul 1 (.reg 2) (.lit 11400714819323198485)) 2 2, .ret true]
private def equalCode : List Instr := [.step (.set 2 (.lit 1)) 1 1, .ret true]

structure Certificate (p : Checked) (q : CheckedProc) where
  worker : MapProbe.Certificate (fun w => PLift (Body w hashCode 1))
    Home.Certificate (fun w => PLift (Body w equalCode 0)) p q

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  return ⟨← MapProbe.certify? p q (fun w => body? w hashCode 1) Home.certify? (fun w => body? w equalCode 0)⟩

private def query (k : UInt64) := some (Value.reference (.word k))
private def bucket (read : Pair → Value) (p : Pair) := Value.reference (p.record read)
def args (read : Pair → Value) (t : Table) (k : UInt64) : Slots :=
  #[some (.reference (t.storage read)),word (mask t.width),query k,none,none,none]

def result (read : Pair → Value) (t : Table) (k : UInt64) : Slots :=
  #[some (.reference (t.storage read)),word (mask t.width),query k,word (digest k),word (t.cursor k).toUInt64,
    (t.get k).map fun v => bucket read ⟨k,v⟩]

private theorem hashed (c : Certificate p q) :
    Returns p policy 3 (frame c.worker.hash.proc #[query k,none]) m true #[query k,word (digest k)] m := by
  let mid := #[query k,none,word k]
  let out := #[query k,word (digest k),word k]
  have mult : runOp policy mid m (.bin .mul 1 (.reg 2) (.lit 11400714819323198485)) = .ok ⟨true,out,m⟩ := by
    unfold out; rw [←digest_op]; rfl
  refine ⟨out,?_,rfl⟩
  rw [frame,entry_vacant_locals c.worker.hash.cert.down.vacant]
  calc
    _ = run p policy c.worker.hash.proc m 2 1 mid := step (ok := true) (c.worker.hash.cert.down.site 0) rfl
    _ = run p policy c.worker.hash.proc m 1 2 out := step (c.worker.hash.cert.down.site 1) mult
    _ = _ := ret (c.worker.hash.cert.down.site 2)

private theorem equal (c : Certificate p q) :
    Returns p policy 2 (frame c.worker.equal.proc #[query k,query k,none]) m true #[query k,query k,word 1] m := by
  let out := #[query k,query k,word 1]
  refine ⟨out,?_,rfl⟩
  rw [frame,entry_vacant_locals c.worker.equal.cert.down.vacant]
  calc
    _ = run p policy c.worker.equal.proc m 1 1 out := step (ok := true) (c.worker.equal.cert.down.site 0) rfl
    _ = _ := ret (c.worker.equal.cert.down.site 1)

private def model (read : Pair → Value) (t : Table) (k : UInt64) : MapProbe.Query :=
  ⟨t.len,t.buckets read,t.width,.word k,digest k,home t.width k⟩

private theorem physical (i : Nat) :
    (model read t k).cells[i]?.join = ((t.at? i).map (Pair.fields read)).map MapScan.Pair.bucket := by
  simp only [model,Table.buckets_at];cases t.at? i <;> rfl

theorem Certificate.probe (c : Certificate p q) (v : t.Valid) :
    Returns p policy (20+6*t.depth k) (frame q (args read t k)) m (t.get k).isSome (result read t k) m := by
  let x := model read t k
  let found := (t.get k).map fun val => (Pair.mk k val).fields read
  have stop : x.reaches p policy q m 11 (t.cursor k) (t.cursor k) found := by
    have slot := physical (read:=read) (t:=t) (k:=k) (t.cursor k)
    rw [v.terminal k] at slot
    unfold found
    cases e : t.get k with
    | none =>
      rw [e] at slot
      exact (c.worker.vacant (x:=x) (v.cursor_fit k) slot).extend (by decide)
    | some val =>
      rw [e] at slot
      exact c.worker.hit (x:=x) (y:=(Pair.mk k val).fields read) (v.cursor_fit k) slot rfl (equal (k:=k) c)
  have walk : x.reaches p policy q m (11+6*t.depth k) (t.pos k 0) (t.cursor k) found := by
    apply MapProbe.Query.walk (t.pos k) (fun i => 6*i) (stop:=stop)
    intro i lt fuel rest
    obtain ⟨y,at_,ne⟩ := Table.before lt
    have inside := Table.inside at_
    have bound := v.depth_lt (by omega) k
    rw [←Table.pos_succ (show i+1<t.width by omega)] at rest
    have slot := physical (read:=read) (t:=t) (k:=k) (t.pos k i)
    rw [at_] at slot
    refine ⟨6,Nat.mul_succ 6 i,c.worker.skip (x:=x) (y:=y.fields read) v.layout inside slot ?_ rest⟩
    exact fun h => ne ((digest_eq ..).1 h)
  rw [Table.start] at walk
  have run_ := c.worker.probe (x:=x) (v.origin_fit k) (physical (home t.width k)) (hashed (k:=k) c)
    (Home.Certificate.locates c.worker.locate.cert v.layout.fits k) walk
  have output : x.result (t.cursor k) found=result read t k := by
    unfold MapProbe.Query.result result found
    cases t.get k <;> rfl
  rw [output,show found.isSome=(t.get k).isSome by simp [found]] at run_
  exact run_.extend (by omega)

end Vive.Core.Reference.Library.WordMap.Candidate
