import Vive.Values.Reference.Operations

/-! Moving two live fields into a record and unpacking it restores the entire
    Values reference frame. The fields can hold arbitrary values, including
    nested resources. The lemmas use the real pack and unpack instructions. -/
namespace Vive.Values.Reference.PacketReceipt

/-- The pending slot holds the fields in declaration order. -/
def pendingSlots (s : Slots) (writer packet pending : Nat) (w p : Value) : Slots :=
  ((s.set! writer none).set! packet none).set! pending (some (.record [w, p]))

/-- Packing moves the fields and preserves reference memory. -/
theorem pack_pair (policy : RunPolicy) (s : Slots) (m : Memory) (writer packet pending : Nat)
    (w p : Value) (hw : liveAt s writer = .ok w) (hp : liveAt s packet = .ok p) :
    runOp policy s m (.pack pending [writer, packet]) =
      .ok ⟨true, pendingSlots s writer packet pending w p, m⟩ := by
  simp [runOp, pendingSlots, List.mapM, List.mapM.loop, hw, hp, bind, Except.bind, pure, Except.pure]

/-- Unpacking restores each field to its destination without allocating. -/
theorem unpack_pair (policy : RunPolicy) (s : Slots) (m : Memory) (writer packet pending : Nat)
    (w p : Value) (h : liveAt s pending = .ok (.record [w, p])) :
    runOp policy s m (.unpack pending [writer, packet]) =
      .ok ⟨true, ((s.set! pending none).set! writer w).set! packet p, m⟩ := by
  simp [runOp, h, bind, Except.bind, pure, Except.pure]

/-- While the record owns the fields, neither source slot retains a copy.
    All other frame slots keep their original contents. -/
theorem pending_footprint (s : Slots) (writer packet pending : Nat) (w p : Value)
    (wp : writer ≠ packet) (wr : writer ≠ pending) (pr : packet ≠ pending)
    (iw : writer < s.size) (ip : packet < s.size) (ir : pending < s.size) :
    let held := pendingSlots s writer packet pending w p
    held[writer]? = some none ∧ held[packet]? = some none ∧
    held[pending]? = some (some (.record [w, p])) ∧
    ∀ i, i ≠ writer → i ≠ packet → i ≠ pending → held[i]? = s[i]? := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pendingSlots, Array.getElem?_setIfInBounds, iw, Ne.symm wp, Ne.symm wr]
  · simp [pendingSlots, Array.getElem?_setIfInBounds, ip, Ne.symm pr]
  · simp [pendingSlots, Array.getElem?_setIfInBounds, ir]
  · intro i a b c
    simp [pendingSlots, Array.getElem?_setIfInBounds, Ne.symm a, Ne.symm b, Ne.symm c]

/-- The whole frame and allocator state are restored for any two distinct live
    source slots and a separate vacant destination. -/
theorem pack_unpack_pair (policy : RunPolicy) (s : Slots) (m : Memory)
    (writer packet pending : Nat) (w p : Value)
    (wp : writer ≠ packet) (wr : writer ≠ pending) (pr : packet ≠ pending)
    (hw : s[writer]? = some (some w)) (hp : s[packet]? = some (some p))
    (hr : s[pending]? = some none) :
    (do let held ← runOp policy s m (.pack pending [writer, packet])
        runOp policy held.slots held.mem (.unpack pending [writer, packet])) =
      .ok ⟨true, s, m⟩ := by
  obtain ⟨iw, _⟩ := Array.getElem?_eq_some_iff.mp hw
  obtain ⟨ip, _⟩ := Array.getElem?_eq_some_iff.mp hp
  obtain ⟨ir, _⟩ := Array.getElem?_eq_some_iff.mp hr
  have lw : liveAt s writer = .ok w := by simp [liveAt, hw]
  have lp : liveAt s packet = .ok p := by simp [liveAt, hp]
  rw [pack_pair policy s m writer packet pending w p lw lp]
  let held := pendingSlots s writer packet pending w p
  have lh : liveAt held pending = .ok (.record [w,p]) := by
    simp [held, pendingSlots, liveAt, Array.getElem?_setIfInBounds, ir]
  change runOp policy held m (.unpack pending [writer, packet]) = _
  rw [unpack_pair _ _ _ _ _ _ w p lh]
  suffices restored : ((held.set! pending none).set! writer w).set! packet p = s by rw [restored]
  apply Array.ext_getElem?
  intro i
  by_cases hw' : writer = i
  · subst i; simp [held, pendingSlots, Array.getElem?_setIfInBounds, hw, iw, Ne.symm wp]
  by_cases hp' : packet = i
  · subst i; simp [held, pendingSlots, Array.getElem?_setIfInBounds, hp, ip]
  by_cases hr' : pending = i
  · subst i; simp [held, pendingSlots, Array.getElem?_setIfInBounds, hr, ir, wr, pr]
  · simp [held, pendingSlots, Array.getElem?_setIfInBounds, hw', hp', hr']

end Vive.Values.Reference.PacketReceipt
