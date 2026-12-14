-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapProbe
import Vive.Core.Reference.Library.OwnerMap.Model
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

private def budget (h e : Cost) : Cost := ⟨h.fixed+e.fixed+14,max (h.rate+e.rate) (e.fixed+6)⟩

private theorem bound (h e : Cost) (n d misses : Nat) :
    h.bound n+2+3+(e.bound n+9+(6*d+(e.bound n+6)*misses)) ≤
      (budget h e).bound (n+d+(1+n)*misses) := by
  let r := (budget h e).rate
  have key : h.rate+e.rate≤r := Nat.le_max_left ..
  have flat : e.fixed+6≤r := Nat.le_max_right ..
  have words := Nat.mul_le_mul_right n key
  have buckets := Nat.mul_le_mul_right d (show 6≤r by omega)
  have each : e.bound n+6≤r*(1+n) := by
    simp only [Cost.bound,Nat.mul_add,Nat.mul_one,Nat.add_mul] at *
    omega
  have collisions := Nat.mul_le_mul_right misses each
  change _ ≤ h.fixed+e.fixed+14+r*(n+d+(1+n)*misses)
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.add_mul,Cost.bound] at *
  omega

def Certificate.cost (c : Certificate K p q) := budget c.worker.hash.cert.cost c.worker.equal.cert.cost

private def Certificate.price (c : Certificate K p q) (k : K) := c.worker.equal.cert.cost.bound (units k)
private def Certificate.spent (c : Certificate K p q) (t : Table K) (k : K) (i : Nat) :=
  6*i+(c.price k+6)*t.collisions k i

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

private theorem count {y : Pair K} (slot : t.at? ((t.search k).pos i)=some y) :
    t.collisions k (i+1)=t.collisions k i+(if digest y.key=digest k then 1 else 0) := by
  rw [Table.collisions,slot]

private theorem increment (i n c : Nat) (match_ : Prop) [Decidable match_] :
    6*(i+1)+(n+6)*(c+if match_ then 1 else 0) = 6*i+(n+6)*c+(if match_ then n+12 else 6) := by
  split <;> simp only [Nat.mul_succ,Nat.add_zero] <;> omega

private theorem charge (c : Certificate K p q) {y : Pair K} (slot : t.at? ((t.search k).pos i)=some y) :
    c.spent t k (i+1) = c.spent t k i + (if digest y.key=digest k then c.price k+12 else 6) := by
  unfold Certificate.spent
  rw [count slot]
  exact increment i (c.price k) (t.collisions k i) (digest y.key=digest k)

private theorem pass_ (c : Certificate K p q) (v : t.Valid) (lt : i<(t.search k).depth)
    (rest : (model read t k).reaches p policy q m f ((t.search k).pos (i+1)) j hit) :
    ∃ fee, c.spent t k (i+1) = c.spent t k i + fee ∧
      (model read t k).reaches p policy q m (f+fee) ((t.search k).pos i) j hit := by
  let x := model read t k
  let s := t.search k
  obtain ⟨y,at_,no⟩ := MapProbe.Search.before lt
  have inside := MapProbe.Search.inside at_
  rw [←(v.search k).advance lt] at rest
  have slot := t.physical (s.pos i) read
  have atRow : t.at? (s.pos i)=some y := at_
  rw [atRow] at slot
  have cost := charge c (t:=t) (k:=k) (i:=i) atRow
  by_cases eq : digest y.key=digest k
  · have vote := test (t:=t) (k:=k) (read:=read) (policy:=policy) (m:=m) c y
    rw [if_neg (show ¬same y.key k by exact Bool.eq_false_iff.mp no)] at vote
    have keep := c.worker.collision (x:=x) (y:=y.fields read) v.layout inside slot eq vote rest
    rw [if_pos eq] at cost
    exact ⟨_,cost,keep.extend (by omega)⟩
  · rw [if_neg eq] at cost
    exact ⟨6,cost,c.worker.skip (x:=x) (y:=y.fields read) v.layout inside slot eq rest⟩

theorem Certificate.probe (c : Certificate K p q) (v : t.Valid) (k : K) (read : Pair K → Value) :
    Returns p policy (c.cost.bound (t.work k)) (frame q (model read t k).args) m
      (t.search k).get.isSome (result read t k) m := by
  let x := model read t k
  let s := t.search k
  let found := s.get.map (Pair.fields read)
  have walk : x.reaches p policy q m (c.price k+9+c.spent t k s.depth) (s.pos 0) s.cursor found :=
    MapProbe.Query.walk s.pos (c.spent t k) (fun _ lt _ rest => pass_ c v lt rest) (stop c v)
  have good : s.Valid := v.search k
  rw [good.start] at walk
  have run_ := c.worker.probe (x:=x) (home_fit t.width k) (t.physical s.origin read)
    (c.worker.hash.cert.executes ⟨k,policy,m⟩) (locates c.worker.locate.cert t.width k) walk
  rw [show found.isSome=s.get.isSome by simp [found]] at run_
  exact run_.extend (bound _ _ _ _ _)

end Vive.Core.Reference.Library.OwnerMap.Probe
