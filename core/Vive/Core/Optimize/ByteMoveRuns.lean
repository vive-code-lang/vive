import Vive.Analysis.Premises
import Vive.Core.Optimize.PatternSteps
import Vive.Core.Optimize.WordUpdate

/-! A same-view byte scan may read its earlier writes. Match every successful
    instruction and successor in the loop; the native guard separately checks
    the direction and complete extents before substituting a snapshot move. -/
namespace Vive.Core.ByteMoveRuns

inductive Direction where | forward | backward
  deriving DecidableEq, Inhabited

structure Cursors where
  data : Nat
  src : Nat
  dst : Nat
  value : Nat

structure Scan extends Cursors where
  direction : Direction
  left : Nat

private abbrev site (p : CheckedProc) (pc : Nat) := (p.followJump pc).val

private def Transfer (p : CheckedProc) (s : Cursors) (pc stop : Nat) :=
  ∃ next err₁ err₂,
    p.code[site p pc]? = some (.step (.byteLoad s.value s.data (.reg s.src) .u8) next err₁) ∧
    p.code[site p next]? = some (.step (.byteStore s.data (.reg s.dst) (.reg s.value) .u8) stop err₂)

private def transfer? (p : CheckedProc) (pc : Nat) :
    Option { r : Cursors × Nat // Transfer p r.1 pc r.2 } := do
  let ⟨.step (.byteLoad v data (.reg src) .u8) next _,r⟩ ← p.instruction? (site p pc) | none
  let ⟨.step (.byteStore out (.reg dst) (.reg val) .u8) stop _,w⟩ ← p.instruction? (site p next) | none
  if h : out = data ∧ val = v then
    return ⟨(⟨data,src,dst,v⟩,stop),_,_,_,r,by rwa [h.1,h.2] at w⟩
  none

private def Bumps (p : CheckedProc) (s : Cursors) (pc stop : Nat) (n : UInt64) :=
  ∃ mid, WordUpdate.Pair p (site p pc) mid stop s.src s.dst n n (site p mid)

private inductive Path (p : CheckedProc) (s : Cursors) (first : Nat) : Direction → Nat → Prop where
  | up (load : Transfer p s first mid)
      (updates : Bumps p s mid last 1) : Path p s first .forward last
  | down (updates : Bumps p s first mid (-1))
      (load : Transfer p s mid last) : Path p s first .backward last

/-- The only updates are wrapping word operations. The two accesses
    use one descriptor and the scan has four distinct words. -/
structure Loop (p : CheckedProc) (head : Nat) extends Scan where
  finish : Nat
  first : Nat
  last : Nat
  test : p.zeroBranch? head = some (left,finish,first)
  private path : ∃ pc no, Path p toCursors first direction pc ∧ WordUpdate.At p (site p pc) left (-1) last no
  private back : p.DirectOrJump last head
  distinct : [data,src,dst,left,value].Nodup
  private mutableView : (p.decl.slots[data]?).any (·.ty.byteCarrier == .mutbytes) = true

private def update (p : CheckedProc) (pc : Nat) := WordUpdate.read? p (site p pc)

def find? {p : CheckedProc} (test : p.zeroBranch? head = some (left,finish,first)) :
    Option (Loop p head) := do
  if let some ⟨(s,pc),copy⟩ := transfer? p first then
    let a ← update p pc
    let b ← update p a.yes
    let bumps ← a.pair? b s.src s.dst 1 1
    close s .forward b.yes (.up copy ⟨_,bumps.down⟩)
  else
    let a ← update p first
    let b ← update p a.yes
    let ⟨(s,pc),copy⟩ ← transfer? p b.yes
    let bumps ← a.pair? b s.src s.dst (-1) (-1)
    close s .backward pc (.down ⟨_,bumps.down⟩ copy)
where
  close (s : Cursors) (d : Direction) (pc : Nat) (path : Path p s first d pc) : Option (Loop p head) := do
    let t ← update p pc
    let done ← t.at? left (-1)
    let back := p.followJump t.yes
    if hit : back.val = head then
      Analysis.Premises.construct? (Loop.mk ⟨s,d,left⟩ finish first t.yes test
        ⟨pc,_,path,done.down⟩ (hit ▸ back.property))
    else none

end Vive.Core.ByteMoveRuns
