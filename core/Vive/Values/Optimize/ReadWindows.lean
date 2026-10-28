import Vive.Values.ScalarInputs.Preservation

/-! Straight-line reads from a shared view at constant offsets from one cursor. -/
namespace Vive.Values.ReadWindows

inductive Step where
  | read (dst offset : Nat) (layout : Option ByteLayout)
  | calculate (op : Op)
  | test (fn : Cmp) (left right : Arg) (otherwise : Nat)
  | invoke (name : String) (args : List Nat) (refused : Nat)

structure Plan where
  view : Nat
  base : Arg
  finish : Nat
  width : Nat
  steps : List Step
  shortRefusal : Option Nat

private def access? : Op → Option (Nat × Nat × Arg × Option ByteLayout)
  | .load dst view index => some (dst,view,index,none)
  | .byteLoad dst view index layout => some (dst,view,index,some layout)
  | _ => none

/-- A literal index is fixed throughout the trace. A register index follows
    the accumulated advances of the original cursor. -/
def relative? (base index : Arg) (advance : Nat) : Option Nat :=
  match base,index with
  | .lit first,.lit i => if first ≤ i then some (i.toNat-first.toNat) else none
  | .reg first,.reg i => if first == i then some advance else none
  | _,_ => none

theorem literal_relative (found : relative? (.lit first) (.lit i) advance = some offset) :
    first.toNat + offset = i.toNat := by
  simp only [relative?] at found
  split at found <;> rename_i order
  · cases found
    have := UInt64.le_iff_toNat_le.mp order
    omega
  · contradiction

/-- Success falls through. Ordinary calls may still leave by their original
    refusal edge after restoring their actuals. A write to the view or cursor
    ends the window unless it advances the cursor by a constant. -/
private def scan (proc : CheckedProc) (observed : List Nat) (first view : Nat) (base : Arg) : Option Plan := Id.run do
  let keeps := fun op => ScalarInputs.untouched view op &&
    match base with | .reg cursor => ScalarInputs.untouched cursor op | .lit _ => true
  let mut offset := 0
  let mut width := 0
  let mut reads := 0
  let mut steps : List Step := []
  let mut best : Option Plan := none
  let mut firstRefusal := 0
  let mut mayRefuseEarly := true
  for pc in [first:min proc.code.size (first+64)] do
    let some (.step op yes no) := proc.code[pc]? | break
    if yes != pc+1 then break
    if pc == first then firstRefusal := no
    mayRefuseEarly := mayRefuseEarly && observed.all (ScalarInputs.untouched · op)
    let refuses := (proc.code[no]?).any fun | .ret false => true | _ => false
    if let some (dst,source,index,layout) := access? op then
      let size := (layout.map ByteLayout.bytes).getD 1
      let some position := relative? base index offset | break
      if source != view || !keeps op || position+size > 64 then break
      let noWrap := match base with | .lit _ => true | .reg _ => position ≤ width
      mayRefuseEarly := mayRefuseEarly && noWrap && refuses
      width := max width (position+size)
      reads := reads+1
      steps := .read dst position layout :: steps
      if reads ≥ 3 && position > 0 then
        best := some ⟨view,base,yes,width,steps,if mayRefuseEarly then some firstRefusal else none⟩
    else
      match op with
      | .bin .add dst (.reg src) (.lit n) =>
        if base == .reg dst && src == dst then
          offset := offset+n.toNat
          if offset ≥ 64 then break
        else if !keeps op then break
      | .set .. | .bin .. | .select .. | .cmp .. | .len .. | .countZeros .. | .call _ _ _ [] =>
        if !keeps op then break
      | _ => break
      if let .call name _ args [] := op then
        -- A checked callee may loop forever, even when it preserves every
        -- returned slot. A short view must execute that call in source order.
        mayRefuseEarly := false
        steps := .invoke name args no :: steps
      else if let .cmp fn left right := op then
        mayRefuseEarly := mayRefuseEarly && refuses
        steps := .test fn left right no :: steps
      else steps := .calculate op :: steps
  return best.map fun plan => { plan with steps := plan.steps.reverse }

/-- Select disjoint regions so that one instruction is copied at most once. -/
def select (proc : CheckedProc) (observed : List Nat) : Array (Option Plan) := Id.run do
  let mut plans := Array.replicate proc.code.size none
  let mut next := 0
  for h : pc in [:proc.code.size] do
    if pc < next then continue
    if let .step op _ _ := proc.code[pc] then
      if let some (_,view,base,_) := access? op then
        if let some plan := scan proc observed pc view base then
          plans := plans.set! pc (some plan)
          next := plan.finish
  return plans

private theorem cursor_add (start : UInt64) (offset : Nat) (fits : start.toNat + offset < 2^64) :
    (start + offset.toUInt64).toNat = start.toNat + offset := by
  have small : offset < 2^64 := by omega
  rw [UInt64.toNat_add]
  change (start.toNat + offset % 2^64) % 2^64 = _
  simp [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fits]

/-- A complete window makes each covered cursor addition representable. -/
theorem cursor_offset (start len : UInt64) (width offset : Nat)
    (full : start.toNat+width ≤ len.toNat) (inside : offset < width) :
    (start + offset.toUInt64).toNat = start.toNat + offset := by
  apply cursor_add
  have bound : len.toNat < 2^64 := len.toNat_lt
  omega

/-- When the next read starts in or at the end of the preceding coverage, its
    cursor cannot wrap. Each successful read extends a contiguous checked
    prefix. If the entire prefix is short, at least one read must refuse. -/
theorem extend_coverage (start len : UInt64) (covered offset size : Nat)
    (previous : start.toNat+covered ≤ len.toNat) (adjacent : offset ≤ covered)
    (read : (start+offset.toUInt64).toNat+size ≤ len.toNat) :
    start.toNat + max covered (offset+size) ≤ len.toNat := by
  have bound : len.toNat < 2^64 := len.toNat_lt
  rw [cursor_add start offset (by omega)] at read
  omega

end Vive.Values.ReadWindows
