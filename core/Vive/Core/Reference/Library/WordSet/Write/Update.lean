-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Write.Assemble

/-! The insertion writes the occupied index’s successor
    link before publishing the predecessor link. The final
    sparse put installs the key at exactly that index. -/
namespace Vive.Core.Reference.Library.WordSet.Write
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]

open Adapter
open WordDeque (Image)
variable {k : Path true} {f : Frame}
private theorem own (x : Group K k) (h : f.object? i=some (.atom (dir k))) :
    liveAt ((env K k x).slots f) i=.ok (src x).dir.owner := (env K k x).held h
private theorem pos (x : Group K k) (y : k.adds) : (addr x).backed (src x).cap :=
  Supply.pos (sound x) (space x y).avail
private theorem at_ (x : Group K k) (y : k.adds) : (link x).backed (src x).cap :=
  Supply.inside (sound x) (space x y).avail
private theorem arg (x : Group K k) (y : k.adds) (a : f.number? p=some (.ref (pointer k))) :
    readArg ((env K k x).slots f) p=.ok ((addr x).offset (src x).cap).toUInt64 := by
  rw [←pointer_ x y]; exact (env K k x).arg a
private theorem slot (x : Group K k) (h : f.number? p=some (.ref .addr)) :
    readArg ((env K k x).slots f) p=.ok ((link x).offset (src x).cap).toUInt64 := (env K k x).arg h

private theorem head (x : Group K k) (y : k.adds) (h : f.object? i=some (.atom (dir k)))
    (a : f.number? p=some (.ref (pointer k))) :
    let e := env K k x
    runOp policy (e.slots f) m (.load j i p)=.ok ⟨true,e.slots (f.set! j (reg .follow)),m⟩ := by
  dsimp only; rw [Directory.load (.inl (own x h)) (sound x).fits (pos x y) (arg x y a),Env.put]; rfl
private theorem pop (x : Group K k) (y : k.adds) (reuse : k.reuse) (h : f.object? i=some (.atom (dir k)))
    (a : f.number? p=some (.ref .addr)) :
    let e := env K k x
    runOp policy (e.slots f) m (.load j i p)=.ok ⟨true,e.slots (f.set! j (reg .next)),m⟩ := by
  have val : (env K k x).value (reg .next)=word ((src x).dir.links (link x)) :=
    congrArg word (Supply.next _ ((space x y).holes.mpr reuse))
  dsimp only
  rw [Directory.load (.inl (own x h)) (sound x).fits (at_ x y) (slot x a),Env.put,val]
private theorem successor (x : Group K k) (y : k.adds) (h : f.object? i=some (.atom (dir k)))
    (a : f.number? p=some (.ref .addr)) (b : f.number? q=some (follow k)) :
    let e := env K k x
    runOp policy (e.slots f) m (.store i p q)=.ok ⟨true,e.slots (f.set! i (atom .touched)),m⟩ := by
  have val := (env K k x).arg b
  rw [follow_ x] at val
  dsimp only; rw [Directory.store (own x h) (sound x).fits (at_ x y) (slot x a) val,Env.put]; rfl
private theorem publish (x : Group K k) (y : k.adds) (h : f.object? i=some (.atom .touched))
    (a : f.number? p=some (.ref (pointer k))) (b : f.number? q=some (.ref .link)) :
    let e := env K k x
    runOp policy (e.slots f) m (.store i p q)=.ok ⟨true,e.slots (f.set! i (atom .linked)),m⟩ := by
  let v := Supply.firstEdit (src x) x.val.key k.issued
  have first : liveAt ((env K k x).slots f) i=.ok v.owner := (env K k x).held h
  have use_ := Directory.store (policy:=policy) (m:=m) first (sound x).fits (pos x y) (arg x y a) ((env K k x).arg b)
  dsimp only; rw [use_,Env.put]; rfl
private theorem put (x : Group K k) (y : k.adds) (h : f.object? i=some (.atom (row k)))
    (a : f.number? p=some (.ref (index k))) (key : f[j]?=some (atom .offer)) :
    let e := env K k x
    runOp policy (e.slots f) m (.sput i p j)=.ok ⟨true,e.slots ((f.set! j .vacant).set! i (atom .filled)),m⟩ := by
  let e := env K k x
  have have_ : Image.Holds (e.slots f) i (src x).row := .inl (e.held h)
  have size := Supply.inside (sound x) (space x y).avail
  have addr : readArg (e.slots f) p=.ok (Supply.index (src x)).toUInt64 := by
    rw [←index_ x y]; exact e.arg a
  have pos := Image.Address.ofWord addr (Nat.lt_trans size (cap_fit (sound x).fits))
  have value : liveAt (e.slots f) j=.ok (WordDeque.Resident.value x.val.key) := by
    have no : x.val.has=false := by rw [←x.val.present,(space x y).miss];rfl
    rw [x.val.toRequest.fresh no]
    exact e.live key rfl
  dsimp only; rw [have_.put pos size (Supply.old (sound x)) value,Env.put,Env.put]; rfl

def place? (k : Path true) (yes : k.adds) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (env K k) op f m) :=
  match op with
  | .load j i p =>
    if h : f.object? i=some (.atom (dir k)) then
      if a : f.number? p=some (.ref (pointer k)) then
        some ⟨true,f.set! j (reg .follow),m,fun x => head x yes h a⟩
      else if a : f.number? p=some (.ref .addr) ∧ k.reuse then
        some ⟨true,f.set! j (reg .next),m,fun x => pop x yes a.2 h a.1⟩ else none
    else none
  | .store i p q =>
    if h : f.object? i=some (.atom (dir k)) ∧ f.number? p=some (.ref .addr) ∧ f.number? q=some (follow k) then
      some ⟨true,f.set! i (atom .touched),m,fun x => successor x yes h.1 h.2.1 h.2.2⟩
    else if h : f.object? i=some (.atom .touched) ∧ f.number? p=some (.ref (pointer k)) ∧ f.number? q=some (.ref .link) then
      some ⟨true,f.set! i (atom .linked),m,fun x => publish x yes h.1 h.2.1 h.2.2⟩ else none
  | .sput i p j =>
    if h : f.object? i=some (.atom (row k)) ∧ f.number? p=some (.ref (index k)) ∧ f[j]?=some (atom .offer) then
      some ⟨true,(f.set! j .vacant).set! i (atom .filled),m,fun x => put x yes h.1 h.2.1 h.2.2⟩ else none
  | _ => none

end Vive.Core.Reference.Library.WordSet.Write
