-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Views
import Vive.Core.Reference.RegionStore

/-! Materialize typed storage in the temporary region store. For octet
    buffers the compiled evaluator uses a pair of array maps. The two
    compiler substitutions agree with the object codec on all inputs. -/
namespace Vive.Core.Reference

/-- The payload of a shared slice excludes the rest of its backing array. -/
def ElementLoan.payload : LoanExtent → Value → Result (Nat × Value)
  | .place _, value => pure (1,.record [value.referent])
  | .fixed n _, value => pure (n,value.referent)
  | .slice, .slice xs first stop =>
    let cells := xs.extract first stop
    pure (cells.size,.record cells.toList)
  | .slice, _ => throw "reference: expected a slice"
  | .buffer _, .buffer _ xs => pure (xs.size,.record xs.toList)
  | .buffer _, _ => throw "reference: expected a buffer"

/-- Native borrows initialized elements directly. Reference represents
    their bytes in a fresh region with a descriptor measured in elements. -/
def lendElements (slots : Slots) (mem : Memory) (root : Nat) (extent : LoanExtent) (elem : Ty) : Result (ByteView × Memory) := do
  let value ← liveAt slots root
  let (count,items) ← ElementLoan.payload extent value
  let shape := ObjectShape.array count (extent.element elem)
  let data := writeObject shape ⟨Array.replicate shape.layout.size 0⟩ 0 items
  return (⟨mem.regions.size, 0, count⟩, {mem with regions := mem.regions.push data})

/-- Restore only initialized elements, retaining the original buffer capacity. -/
def ElementLoan.restore (extent : LoanExtent) (elem : Ty) (data : ByteArray) (value : Value) : Option Value :=
  match extent with
  | .place shape => readObject shape data 0
  | .fixed n shape => readObject (.array n (shape.getD (.scalar elem))) data 0
  | .slice => none
  | .buffer shape => do
    let .buffer cap xs := value | none
    let .record ys ← readObject (.array xs.size shape) data 0 | none
    return .buffer cap ys.toArray

namespace ElementLoan

private theorem octet_size : (ObjectShape.scalar .octet).layout.size = 1 := by rw [ObjectShape.layout.eq_def];rfl

@[inline] private def raw (v : Value) := (inline (ObjectCodec.raw? v)).get!.toUInt8

private theorem scalar (bs : ByteArray) (i : Nat) (v : Value) :
    writeObject (.scalar .octet) bs i v = bs.set! i (raw v) := by
  rw [writeObject.eq_def]
  simp [raw,Id.run,octet_size,ObjectCodec.spread,CopyBytes.writeBytes,ObjectCodec.lane]

private def place (bs : ByteArray) (item : Value × Nat) := bs.set! item.2 (raw item.1)

private theorem fill (xs : List Value) (base : Nat) (d : ByteArray) (fit : base+xs.length=d.size) :
    ((xs.zipIdx base).foldl place d).data[i]? =
      if i < base then d.data[i]? else xs[i-base]?.map raw := by
  induction xs generalizing base d with
  | nil =>
    by_cases keep : i < base
    · simp [keep]
    · have gone : d.data[i]? = none := Array.getElem?_eq_none (by simp [ByteArray.size] at fit; omega)
      simp [keep,gone]
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.foldl_cons,ih _ _ (by simp [place,ByteArray.set!,ByteArray.size] at *; omega)]
    by_cases old : i < base
    · simp [old,Nat.lt_succ_of_lt old,place,ByteArray.set!,Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_ne (by omega : base ≠ i)]
    by_cases now : i = base
    · subst i
      have inside : base < d.data.size := by simp [ByteArray.size] at fit;omega
      simp [place,ByteArray.set!,Array.set!_eq_setIfInBounds,inside]
    have skip : ¬i < base+1 := by omega
    simp [old,skip,show i-base=(i-(base+1))+1 by omega]

theorem writeOctetBuffer (xs : Array Value) :
    writeObject (.array xs.size (.scalar .octet)) ⟨Array.replicate xs.size 0⟩ 0 (.record xs.toList) =
      ⟨xs.map raw⟩ := by
  rw [writeObject.eq_def]
  simp only [scalar,octet_size,Nat.mul_one,Nat.zero_add,Id.run]
  change xs.toList.zipIdx.foldl place ⟨Array.replicate xs.size 0⟩ = _
  change ByteArray.mk (xs.toList.zipIdx.foldl place ⟨Array.replicate xs.size 0⟩).data = _
  congr 1
  apply Array.ext_getElem?
  intro i
  rw [fill _ _ _ (by simp [ByteArray.size])]
  simp

private theorem readOctet (bs : ByteArray) (i : Nat) :
    readObject (.scalar .octet) bs i = some (.octet bs[i]!) := by
  rw [readObject.eq_def,octet_size]
  simp [ObjectCodec.decode,ObjectCodec.gather,ObjectCodec.word,ObjectCodec.place,Nat.fold_succ,Ty.intDomain?,guard]
  generalize bs[i]! = b
  have bound := UInt8.toNat_lt b
  have decoded : IntDomain.octet.rep.decode b.toUInt64 = (b.toNat : Int) := by
    change ((b.toUInt64.toNat : Int)-0) % 256 + 0 = _
    rw [UInt8.toNat_toUInt64]
    omega
  have valid : IntDomain.octet.contains b.toNat := by
    simp only [IntDomain.contains,Bool.and_eq_true,decide_eq_true_eq]
    change 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) ≤ 255
    omega
  simp [decoded,valid,integerValue,intWord]
  apply UInt8.toNat_inj.mp
  simp
  omega

theorem readOctetBuffer (bs : ByteArray) (full : n = bs.size) :
    readObject (.array n (.scalar .octet)) bs 0 =
      some (.record (bs.data.map Value.octet).toList) := by
  subst n
  rw [readObject.eq_def]
  simp [readOctet,octet_size]
  have read (xs : List Nat) : xs.mapM (fun i => some (Value.octet bs[i]!)) =
      some (xs.map fun i => Value.octet bs[i]!) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons,ih]
  rw [read]
  simp
  apply List.ext_getElem
  · simp [ByteArray.size]
  · intro i h _
    have ok : i < bs.size := by simpa using h
    simp [getElem!_pos bs i ok]
    rfl

theorem restoreOctetBuffer (data : ByteArray) (same : xs.size = data.size) :
    ElementLoan.restore (.buffer (.scalar .octet)) .octet data (.buffer cap xs) =
      some (.buffer cap (data.data.map Value.octet)) := by
  simp [ElementLoan.restore,readOctetBuffer _ same]
  apply Array.toList_inj.mp; simp

private def fastRestore (extent : LoanExtent) (elem : Ty) (data : ByteArray) (value : Value) : Option Value :=
  match extent,value with
  | .buffer (.scalar .octet), .buffer cap xs =>
    if xs.size == data.size then some (.buffer cap (data.data.map Value.octet))
    else ElementLoan.restore extent elem data value
  | _, _ => ElementLoan.restore extent elem data value

@[csimp] private theorem restore_eq : ElementLoan.restore = fastRestore := by
  funext ext elem data value
  unfold fastRestore
  split <;> try rfl
  split <;> try rfl
  rename_i full
  exact restoreOctetBuffer data (eq_of_beq full)

private theorem octet_extent (n : Nat) : (ObjectShape.array n (.scalar .octet)).layout.size = n := by
  rw [ObjectShape.layout.eq_def]
  simp [octet_size]

private def fastLend (slots : Slots) (mem : Memory) (root : Nat) (extent : LoanExtent) (elem : Ty) :
    Result (ByteView × Memory) := do
  if extent matches .buffer (.scalar .octet) then
    let .buffer _ xs ← liveAt slots root | throw "reference: expected a buffer"
    return (⟨mem.regions.size,0,xs.size⟩,{mem with regions := mem.regions.push ⟨xs.map raw⟩})
  lendElements slots mem root extent elem

@[csimp] private theorem lend_eq : lendElements = fastLend := by
  funext slots mem root extent elem
  unfold fastLend
  split
  · unfold lendElements
    cases liveAt slots root with
    | error e => rfl
    | ok v =>
      cases v <;> try rfl
      simp only [↓reduceIte,bind,Except.bind,pure,Except.pure,ElementLoan.payload,LoanExtent.element,octet_extent,writeOctetBuffer]
  · rfl

theorem lendOctetBuffer (bs : ByteArray) (live : liveAt slots root = .ok (.buffer cap (bs.data.map Value.octet))) :
    lendElements slots mem root (.buffer (.scalar .octet)) .octet =
      .ok (⟨mem.regions.size,0,bs.size⟩,{mem with regions := mem.regions.push bs}) := by
  rw [lend_eq]
  have octets : (bs.data.map Value.octet).map raw = bs.data := by
    simp [Array.map_map,Function.comp_def,raw,ObjectCodec.raw?]
  simp only [fastLend,live,bind,Except.bind,pure,Except.pure,↓reduceIte,Array.size_map,octets,ByteArray.size]

end ElementLoan

def returnElements (slots : Slots) (mem : Memory) (loan root : Nat) (extent : LoanExtent) (elem : Ty) (edit : Bool) :
    Result (Value × Memory) := do
  let view ← readByteView slots loan
  let value ← liveAt slots root
  let .stored region := view.region | return (value,mem)
  let item ← if !edit then pure value else do
    let some updated := ElementLoan.restore extent elem mem.regions[region]! value
      | throw "reference: invalid element loan restoration"
    pure updated
  return (item,reclaimRegion mem region)

end Vive.Core.Reference
