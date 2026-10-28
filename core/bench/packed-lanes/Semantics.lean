import Vive.Values.PackedLane

namespace Vive.Values.PackedLane
open Reference Reference.Machine

/-- Executing the checked projection takes exactly two word assignments and a
    return. It restores the source caller and carries the same memory. -/
theorem Projection.exec_return (q : Projection mapper) (k : Continuation)
    (sample shift : UInt64) (tail : Slots) :
    let inSlots : Slots := #[some (.word sample),some (.word shift)] ++ tail
    let result := Bin.band.eval (Bin.shr.eval sample shift) 255
    let outSlots := inSlots.set! 0 (some (.word result))
    exec program policy (fuel+3) ⟨mapper,0,inSlots⟩ (k :: stack) m =
      exec program policy fuel {k.caller with pc := k.yes, slots := restoreArgs k.caller.slots k.args (restoreParents k.parents outSlots)} stack m := by
  dsimp only
  let s : Slots := #[some (.word sample),some (.word shift)] ++ tail
  let middle := s.set! 0 (some (.word (Bin.shr.eval sample shift)))
  let shifted := Bin.shr.eval sample shift
  let projected := Bin.band.eval shifted 255
  let out := s.set! 0 (some (.word projected))
  have r0 : readArg s (.reg 0) = .ok sample := by simp [s,readArg,liveAt,Array.getElem?_append,bind,Except.bind,pure,Except.pure]
  have r1 : readArg s (.reg 1) = .ok shift := by simp [s,readArg,liveAt,Array.getElem?_append,bind,Except.bind,pure,Except.pure]
  have r2 : readArg middle (.reg 0) = .ok shifted := by simp [middle,s,shifted,readArg,liveAt,Array.getElem?_append,bind,Except.bind,pure,Except.pure]
  have overwrite : middle.set! 0 (some (.word projected)) = out := by simp [middle,out,Array.set!_eq_setIfInBounds]
  have first : advance program policy ⟨mapper,0,s⟩ (k :: stack) m = .ok (.next ⟨mapper,1,middle⟩ (k :: stack) m) := by
    simp [advance,q.shift,runOp,r0,r1,middle,bind,Except.bind,pure,Except.pure]
  have mask : advance program policy ⟨mapper,1,middle⟩ (k :: stack) m = .ok (.next ⟨mapper,2,out⟩ (k :: stack) m) := by
    have literal : readArg middle (.lit 255) = .ok 255 := rfl
    rw [← overwrite]
    simp [advance,q.mask,runOp,r2,literal,projected,bind,Except.bind,pure,Except.pure]
  have ret : advance program policy ⟨mapper,2,out⟩ (k :: stack) m = .ok (.next {k.caller with pc := k.yes, slots := restoreArgs k.caller.slots k.args (restoreParents k.parents out)} stack m) := by
    simp [advance,q.ret,bind,Except.bind,pure,Except.pure]
  change exec program policy (fuel+3) ⟨mapper,0,s⟩ (k :: stack) m = _
  simp only [exec,first,mask,ret,bind,Except.bind]
  rfl

/-- The byte lanes in the public map body are combined with XOR. The earlier
    field-load interpreter used OR for the same disjoint octets. -/
def assemble (l : ByteLayout) (withOr : Bool) (a b c d : UInt8) : UInt64 :=
  let shifted (i : Nat) (v : UInt8) := Bin.shl.eval v.toUInt64 (l.shiftAt i).toUInt64
  let combine (x y : UInt64) := if withOr then x ||| y else x ^^^ y
  let two := combine (shifted 0 a) (shifted 1 b)
  let three := if 2 < l.bytes then combine two (shifted 2 c) else two
  if 3 < l.bytes then combine three (shifted 3 d) else three

private def originalByte (l : ByteLayout) (j : Nat) (a b c d : UInt8) : UInt8 :=
  [a,b,c,d].getD (if l.bigEndian then l.bytes-1-j else j) 0

set_option maxHeartbeats 6000000 in
/-- The ordinary private mapper returns precisely the selected physical octet
    on every admitted aligned selector, for both source layouts. -/
theorem selected_byte (l : ByteLayout) (j : Nat) (withOr : Bool) (a b c d : UInt8)
    (min : 2 ≤ l.bytes) (max : l.bytes ≤ 4) (inside : j < l.bytes) :
    (Bin.band.eval (Bin.shr.eval (assemble l withOr a b c d) (8*j).toUInt64) 255).toUInt8 =
      originalByte l j a b c d := by
  have lanes : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases lanes with rfl|rfl|rfl|rfl <;> cases l <;> cases withOr <;>
    simp [ByteLayout.bytes] at min max inside
  all_goals
    simp [assemble,originalByte,ByteLayout.shiftAt,ByteLayout.bytes,ByteLayout.bigEndian,Bin.eval,List.getD]
  all_goals
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_and,UInt8.toBitVec_xor,UInt8.toBitVec_or,UInt64.toBitVec_toUInt8,UInt8.toBitVec_toUInt64,UInt64.toBitVec_xor,UInt64.toBitVec_or,
      UInt64.toBitVec_shiftLeft,UInt64.toBitVec_shiftRight,UInt64.toBitVec_and]
    apply BitVec.eq_of_getLsbD_eq
    intro bit bound
    have choices : bit=0 ∨ bit=1 ∨ bit=2 ∨ bit=3 ∨ bit=4 ∨ bit=5 ∨ bit=6 ∨ bit=7 := by omega
    rcases choices with h|h|h|h|h|h|h|h <;> subst bit <;>
      simp [BitVec.ushiftRight_eq',BitVec.shiftLeft_eq',BitVec.getLsbD_setWidth,← BitVec.getLsbD_eq_getElem]

theorem masked_fits (src shift : UInt64) : Bin.band.eval (Bin.shr.eval src shift) 255 ≤ 255 := by
  exact UInt64.and_le_right

/-- Every scalar byte skipped by the counted loop occurs inside the real
    source extent. Its final scalar iteration starts at a complete element. -/
theorem prefix_extent {n w lane i : Nat} (width : 0 < w) (whole : n % w = 0)
    (many : w < n) (laneFits : lane < w) (prior : i < n/w-1) :
    i*w+lane < n ∧ (n/w-1)*w+w = n ∧ n/w-1 < n/w := by
  have countPos : 0 < n/w := (Nat.div_pos (by omega) width)
  have complete : n/w*w = n := by have := Nat.mod_add_div n w; simpa [whole,Nat.mul_comm] using this
  have addOne : n/w-1+1 = n/w := by omega
  have fit := Nat.mul_le_mul_right w (show i+1 ≤ n/w by omega)
  have last := congrArg (· * w) addOne
  change (n/w-1+1)*w = (n/w)*w at last
  simp only [Nat.add_mul,Nat.one_mul] at fit last
  omega

def putByte (dst : ByteView) (i : Nat) (byte : UInt8) (m : Memory) : Memory :=
  {m with regions := m.regions.set! dst.region (m.regions[dst.region]!.set! (dst.start+i) byte)}

private theorem store_in_range (view : readByteView s target = .ok dst)
    (index : readArg s idx = .ok i) (source : readArg s arg = .ok v)
    (available : i.toNat+1 ≤ dst.length) (fits : v ≤ 255) :
    runOp policy s m (.byteStore target idx arg .u8) = .ok ⟨true,s,putByte dst i.toNat v.toUInt8 m⟩ := by
  have max : ByteLayout.u8.maxValue = 255 := by decide
  have noOverflow : ¬ 255 < v := UInt64.not_lt.mpr fits
  simp [runOp,view,index,source,putByte,ByteLayout.bytes,max,noOverflow,Nat.not_lt.mpr available,
    ByteLayout.shiftAt,Std.Range.forIn_eq_forIn_range',List.range',Id.run,bind,Except.bind,pure,Except.pure]

/-- A real checked store from this mapper takes the success edge and changes
    exactly the destination byte in interpreter memory, even with a suspended
    caller. All other regions and slots retain their previous values. -/
theorem advance_selected_store (l : ByteLayout) (j : Nat) (withOr : Bool) (a b c d : UInt8)
    (min : 2 ≤ l.bytes) (max : l.bytes ≤ 4) (inside : j < l.bytes)
    (hit : proc.code[pc]? = some (.step (.byteStore target idx arg .u8) yes no))
    (view : readByteView s target = .ok dst) (index : readArg s idx = .ok i)
    (source : readArg s arg = .ok (Bin.band.eval (Bin.shr.eval (assemble l withOr a b c d) (8*j).toUInt64) 255))
    (available : i.toNat+1 ≤ dst.length) :
    advance program policy ⟨proc,pc,s⟩ stack m =
      .ok (.next ⟨proc,yes,s⟩ stack (putByte dst i.toNat (originalByte l j a b c d) m)) := by
  have actual := store_in_range (policy := policy) (m := m) view index source available (masked_fits ..)
  rw [selected_byte l j withOr a b c d min max inside] at actual
  simp [advance,hit,actual,bind,Except.bind,pure,Except.pure]

end Vive.Values.PackedLane
