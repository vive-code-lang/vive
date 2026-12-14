-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Loans
import Vive.Core.Reference.FrameOccupancy.Ready.Objects
import Vive.Core.CopyBytes.Access

/-! Readiness of byte and octet instructions. A range or value outside
    the permitted interval takes an ordinary refusal edge. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

def SeriesOperands (row : Facts) : Option (WindowSeries Arg) → Prop
  | none => True
  | some s => WordOperand row s.pitch ∧ WordOperand row s.rows ∧ WordOperand row s.index

instance (row series) : Decidable (SeriesOperands row series) := by
  cases series <;> unfold SeriesOperands <;> infer_instance

def ByteOperands (row : Facts) : Op → Prop
  | .restore root view extent elem edit =>
    (row[view]!.fits .bytes ∧ row[root]!.present = some true) ∧ (extent.element elem).plain ∧
      (extent = .slice → edit = false) ∧ ((extent matches .buffer _) → row[root]!.fits (.buffer elem))
  | .lend _ src extent elem =>
    row[src]!.present = some true ∧ (extent = .slice → row[src]!.fits (.slice elem)) ∧
      ((extent matches .buffer _) → row[src]!.fits (.buffer elem))
  | .equalViews _ left right => compares row left right
  | .object op => ObjectOperands row op
  | .byteLoad _ src i _ => row[src]!.fits .bytes ∧ WordOperand row i
  | .byteStore src i v _ => row[src]!.fits .bytes ∧ WordOperand row i ∧ WordOperand row v
  | .openWindow w => row[w.source]!.fits .bytes ∧ WordOperand row w.start ∧ WordOperand row w.count ∧
      SeriesOperands row w.series?
  | .octetLoad _ src i _ => row[src]!.fits (.slice .octet) ∧ WordOperand row i
  | .octetFind _ src needle _ => row[src]!.fits (.slice .octet) ∧ row[needle]!.fits .octet
  | _ => False

instance (row op) : Decidable (ByteOperands row op) := by
  cases op <;> unfold ByteOperands <;> infer_instance

private theorem Matches.windowStart (seen : Matches rs args row s)
    (start : WordOperand row first) (valid : SeriesOperands row series) :
    ∃ offset, readWindowStart s first len width series = .ok offset := by
  obtain ⟨_,a⟩ := seen.word start
  cases series with
  | none => simp [readWindowStart,a,bind,Except.bind,pure,Except.pure]
  | some series =>
    obtain ⟨_,p⟩ := seen.word valid.1
    obtain ⟨_,r⟩ := seen.word valid.2.1
    obtain ⟨_,i⟩ := seen.word valid.2.2
    simp [readWindowStart,a,p,r,i,bind,Except.bind,pure,Except.pure]

private theorem octets {cells : Array Value} (typed : ∀ v ∈ cells, Shaped rs .octet v) (i : Nat) (inRange : i < cells.size) :
    ∃ v, cells[i]? = some (.octet v) := by
  generalize hx : cells[i] = item
  have ok := typed _ (hx ▸ Array.getElem_mem inRange)
  cases ok
  exact ⟨_,Array.getElem?_eq_some_iff.mpr ⟨_,hx⟩⟩

theorem Matches.runsBytes (seen : Matches rs args row s) (ok : ByteOperands row op) :
    ∃ out, runOp policy s m op = .ok out := by
  cases op <;> try contradiction
  case lend dst src extent elem =>
    cases extent with
    | fixed _ _ | place _ =>
      obtain ⟨_,value⟩ := seen.live ok.1
      simp [runOp,lendElements,ElementLoan.payload,value,bind,Except.bind,pure,Except.pure]
    | slice =>
      obtain ⟨_,value,shape⟩ := seen.operand (ok.2.1 rfl)
      cases shape
      simp [runOp,lendElements,ElementLoan.payload,value,bind,Except.bind,pure,Except.pure]
    | buffer _ =>
      obtain ⟨_,value,shape⟩ := seen.operand (ok.2.2 rfl)
      cases shape
      simp [runOp,lendElements,ElementLoan.payload,value,bind,Except.bind,pure,Except.pure]
  case restore root view n elem edit =>
    obtain ⟨w,read⟩ := seen.byteView ok.1.1
    obtain ⟨v,held⟩ := seen.live ok.1.2
    cases key : w.region with
    | immutable _ => simp [runOp,returnElements,read,held,key,bind,Except.bind,pure,Except.pure]
    | stored r =>
      cases edit
      · simp [runOp,returnElements,read,held,key,bind,Except.bind,pure,Except.pure]
      have decoded : ∃ x, ElementLoan.restore n elem m.regions[r]! v = some x := by
        cases n with
        | slice => exact Bool.noConfusion (ok.2.2.1 rfl)
        | fixed len shape =>
          obtain ⟨_,made⟩ := ObjectCodec.array_items (s := shape.getD (.scalar elem)) (n := len)
            (data := m.regions[r]!) (off := 0) ok.2.1
          exact ⟨_,made⟩
        | place shape => exact Option.isSome_iff_exists.mp (ObjectCodec.plain_decodes ok.2.1)
        | buffer shape =>
          obtain ⟨_,src,shaped⟩ := seen.operand (ok.2.2.2 rfl)
          cases Except.ok.inj (src.symm.trans held)
          cases shaped with
          | @buffer xs _ _ items =>
            obtain ⟨_,made⟩ := ObjectCodec.array_items (s := shape) (n := xs.size)
              (data := m.regions[r]!) (off := 0) ok.2.1
            simp [ElementLoan.restore,made]
      obtain ⟨_,made⟩ := decoded
      simp [runOp,returnElements,read,held,key,made,bind,Except.bind,pure,Except.pure]
  case equalViews =>
    obtain ⟨_,ran⟩ := seen.compareViews (m := m) ok
    simp only [runOp,ran,bind,Except.bind]
    exact ⟨_,rfl⟩
  case object => exact seen.runsObject ok
  case byteLoad =>
    obtain ⟨_,v⟩ := seen.byteView ok.1
    obtain ⟨_,i⟩ := seen.word ok.2
    simp only [runOp,v,i,bind,Except.bind]
    split <;> exact ⟨_,rfl⟩
  case byteStore src index value layout =>
    obtain ⟨v,view⟩ := seen.byteView ok.1
    obtain ⟨addr,i⟩ := seen.word ok.2.1
    obtain ⟨x,word⟩ := seen.word ok.2.2
    by_cases allowed : (addr.toNat + layout.bytes ≤ v.length ∧ x ≤ layout.maxValue) ∧ v.external
    · exact ⟨_,RepeatedStores.run_store_field view i word allowed.1.1 allowed.1.2 allowed.2⟩
    · simp only [runOp,view,i,word,bind,Except.bind]
      split
      · exact ⟨_,rfl⟩
      · rename_i within
        exact (allowed (by simpa using within)).elim
  case openWindow w =>
    obtain ⟨v,view⟩ := seen.byteView ok.1
    obtain ⟨n,width⟩ := seen.word ok.2.2.1
    obtain ⟨start,offset⟩ := seen.windowStart (len := v.length.toUInt64) (width := n) ok.2.1 ok.2.2.2
    cases w
    simp only [runOp,view,width,offset,bind,Except.bind]
    split <;> exact ⟨_,rfl⟩
  case octetFind =>
    obtain ⟨_,view,shape⟩ := seen.operand ok.1
    obtain ⟨_,needle,tag⟩ := seen.operand ok.2
    cases shape; cases tag
    simp only [runOp,view,needle,bind,Except.bind]
    split <;> exact ⟨_,rfl⟩
  case octetLoad dst src index layout =>
    obtain ⟨_,view,shape⟩ := seen.operand ok.1
    obtain ⟨n,i⟩ := seen.word ok.2
    cases shape with
    | @slice cells _ lo hi items bounds =>
      simp only [runOp,view,i,bind,Except.bind]
      split
      · exact ⟨_,rfl⟩
      · rename_i room
        rw [Std.Range.forIn_eq_forIn_range']
        generalize eq : (forIn (_ : List Nat) _ _ : Result UInt64) = result
        have success : ∃ word, result = .ok word := by
          rw [←eq]
          apply traverseList
          intro lane inside s
          simp [List.mem_range'] at inside
          obtain ⟨b,h⟩ := octets items (lo+n.toNat+lane) (by omega)
          simp only [h]
          exact ⟨_,rfl⟩
        obtain ⟨_,rfl⟩ := success
        exact ⟨_,rfl⟩

end Vive.Core.Reference.FrameOccupancy.Composition
