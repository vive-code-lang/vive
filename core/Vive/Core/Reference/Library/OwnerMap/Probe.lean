-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapProbe
import Vive.Core.Reference.Library.OwnerMap.Path
import Vive.Core.Reference.Library.WordMap.Home
import Vive.Core.Reference.Library.OwnerKey.Hash
import Vive.Core.Reference.Library.OwnerKey.Comparison

/-! Structural probes account for each comparison of equal digests,
    including every false match before the terminal bucket. -/
namespace Vive.Core.Reference.Library.OwnerMap.Probe
open Machine Adapter
open ContentKey
variable {K : Type} [ContentKey K]
open WordMap (mask)

private def code : List Instr := [.step (.bin .band 2 (.reg 1) (.reg 0)) 1 1,.ret true]
private abbrev Locate (q : CheckedProc) := PLift (Body q code 0)

private theorem locates (c : Locate q) (n : Nat) (k : K) :
    Returns p policy 2 (frame q #[word (mask n),word (digest k),none]) m true
      #[word (mask n),word (digest k),word (home n k).toUInt64] m := by
  let out := #[word (mask n),word (digest k),word (digest k &&& mask n)]
  rw [show (home n k).toUInt64=(digest k &&& mask n) from UInt64.ofNat_toNat,frame,entry_vacant_locals c.down.vacant]
  refine ⟨out,?_,rfl⟩
  calc
    _ = run p policy q m 1 1 out := step (ok:=true) (c.down.site 0) rfl
    _ = _ := ret (c.down.site 1)

instance : WordMap.Home.Select K where
  read? _ q := do
    let c ← body? q code 0
    return ⟨fun _ key => (locates c _ key).extend (Nat.le_succ _)⟩

structure Certificate (K : Type) [ContentKey K] (p : Checked) (q : CheckedProc) where
  worker : MapProbe.Certificate (Implementation (OwnerKey.Hash.spec (K:=K)) p) Locate
    (Implementation (OwnerKey.Comparison.spec (K:=K)) p) p q

def certify? [Operations K] [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Certificate K p q) := do
  return ⟨← MapProbe.certify? p q (OwnerKey.Hash.certify? p) (fun w => body? w code 0)
    (OwnerKey.Comparison.certify? p)⟩

def model (read : Pair K → Value) (t : Table K) (k : K) : MapProbe.Query :=
  ⟨t.len,t.buckets read,t.width,stored k,digest k,home t.width k⟩
def result (read : Pair K → Value) (t : Table K) (k : K) :=
  let s := t.search k
  (model read t k).result s.cursor (s.get.map (Pair.fields read))

def Certificate.cost (c : Certificate K p q) :=
  Path.budget c.worker.hash.cert.cost c.worker.equal.cert.cost 14

private def Certificate.price (c : Certificate K p q) (k : K) := c.worker.equal.cert.cost.bound (units k)

variable {t : Table K} {k : K} {read : Pair K → Value} {p : Checked} {q : CheckedProc}

private theorem test (c : Certificate K p q) (y : Pair K) :
    let x := model read t k
    Returns p policy (c.price k) (frame c.worker.equal.proc (x.comparison (y.fields read) none)) m true
      (x.comparison (y.fields read) (word (if same y.key k then 1 else 0))) m :=
  c.worker.equal.cert.executes ⟨y.key,k,policy,m⟩

private theorem stop (c : Certificate K p q) (v : t.Valid) :
    let s := t.search k
    (model read t k).reaches p policy q m (c.price k+9) s.cursor s.cursor (s.get.map (Pair.fields read)) := by
  let x := model read t k
  let s := t.search k
  have good : s.Valid := v.search k
  have fit := good.cursor_fit (home_fit t.width k) v.layout.fits
  have slot : x.cells[s.cursor]?.join=((s.at? s.cursor).map (Pair.fields read)).map MapScan.Pair.bucket :=
    t.physical s.cursor read
  rw [good.terminal] at slot
  change x.reaches p policy q m _ s.cursor s.cursor (s.get.map (Pair.fields read))
  cases e : s.get with
  | none =>
    rw [e] at slot
    exact (c.worker.vacant (x:=x) fit slot).extend (by omega)
  | some y =>
    rw [e] at slot
    have yes : same y.key k := show s.accepts y from List.find?_some e
    have vote := test (t:=t) (k:=k) (read:=read) (policy:=policy) (m:=m) c y
    rw [if_pos yes] at vote
    exact c.worker.hit (x:=x) (y:=y.fields read) fit slot (same_hash yes) vote

private theorem pass_ (c : Certificate K p q) (v : t.Valid) (i : Nat) (y : Pair K)
    (row : t.at? i=some y) (no : ¬same y.key k) (fuel : Nat)
    (rest : (model read t k).reaches p policy q m fuel (WordMap.next t.width i) j hit) :
    (model read t k).reaches p policy q m (fuel+Path.fee k (c.price k) y) i j hit := by
  let x := model read t k
  have inside := WordMap.Table.inside row
  have slot := t.physical i read
  rw [row] at slot
  unfold Path.fee
  by_cases eq : digest y.key=digest k
  · have vote := test (t:=t) (k:=k) (read:=read) (policy:=policy) (m:=m) c y
    rw [if_neg no] at vote
    rw [if_pos eq,←Nat.add_assoc]
    exact c.worker.collision (x:=x) (y:=y.fields read) v.layout inside slot eq vote rest
  · rw [if_neg eq]
    exact c.worker.skip (x:=x) (y:=y.fields read) v.layout inside slot eq rest

theorem Certificate.probe (c : Certificate K p q) (v : t.Valid) (k : K) (read : Pair K → Value) :
    Returns p policy (c.cost.bound (t.work k)) (frame q (model read t k).args) m
      (t.search k).get.isSome (result read t k) m := by
  let x := model read t k
  let s := t.search k
  let found := s.get.map (Pair.fields read)
  let reach n i := x.reaches p policy q m n i s.cursor found
  have drive := Path.walk (go:=reach) (k:=k) v (c.price k) (pass_ c v) (stop c v)
  have walk : reach (c.price k+9+Path.spent t k (c.price k) s.depth) x.start := drive
  have run_ := c.worker.probe (x:=x) (home_fit t.width k) (t.physical s.origin read)
    (c.worker.hash.cert.executes ⟨k,policy,m⟩) (locates c.worker.locate.cert t.width k) walk
  rw [show found.isSome=s.get.isSome by simp [found]] at run_
  have work := Path.bound c.worker.hash.cert.cost c.worker.equal.cert.cost 14 (units k) s.depth (t.collisions k s.depth)
  apply run_.extend
  change c.worker.hash.cert.cost.bound (units k)+2+3+(c.price k+9+Path.spent t k (c.price k) s.depth) ≤ _
  change _ ≤ c.cost.bound (t.work k) at work
  unfold Certificate.price Path.spent
  omega

end Vive.Core.Reference.Library.OwnerMap.Probe
