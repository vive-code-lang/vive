import Vive.Core.LowWordPlan
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.WordUpdate

/-! Strip-mine a single counted loop of local word operations and contiguous
    reads. An extent guard selects the block loop. Its scalar tail and the
    original checked path preserve the last partial block and every refusal. -/
namespace Vive.Core.StripLoop

inductive Statement where
  | set (dst : Nat) (value : Arg)
  | bin (fn : Bin) (dst : Nat) (a b : Arg)
  | read (dst view : Nat) (layout : ByteLayout)

def Statement.source (counter : Nat) : Statement → Op
  | .set d a => .set d a
  | .bin f d a b => .bin f d a b
  | .read d v l => .byteLoad d v (.reg counter) l

def Statement.dst : Statement → Nat
  | .set d _ | .bin _ d .. | .read d .. => d

def Statement.view? : Statement → Option Nat
  | .read _ v _ => some v
  | _ => none

private def statement? (counter : Nat) : Op → Option Statement
  | .set d a => some (.set d a)
  | .bin f d a b => some (.bin f d a b)
  | .byteLoad d v (.reg i) l => if i == counter then some (.read d v l) else none
  | _ => none

theorem statement_source (ok : statement? counter op = some stmt) : stmt.source counter = op := by
  cases op <;> simp [statement?] at ok
  case set | bin => cases ok; rfl
  case byteLoad d v idx l =>
    cases idx <;> simp [statement?] at ok
    rcases ok with ⟨rfl,rfl⟩; rfl

private def localWord (p : CheckedProc) (d : Nat) := p.decl.args.length ≤ d &&
  (p.decl.locals[d-p.decl.args.length]?).any (·.ty == .word)

private def readsFit (p : CheckedProc) (stride : UInt64) : Statement → Bool
  | .read _ v l => (p.decl.args[v]?).any (·.ty == .bytes) && l.bytes == stride.toNat
  | _ => true

/-- The straight-line fragment preserves both controlling slots and each source
    read's address, width, view, success edge and failure destination. -/
structure Step (p : CheckedProc) (counter limit : Nat) (stride : UInt64) (pc next : Nat) (s : Statement) : Prop where
  edge : ∃ no, p.code[pc]? = some (.step (s.source counter) next no)
  counterUnchanged : s.dst ≠ counter
  limitUnchanged : s.dst ≠ limit
  wordLocal : localWord p s.dst
  reads : readsFit p stride s

inductive Steps (p : CheckedProc) (counter limit : Nat) (stride : UInt64) :
    Nat → Nat → List Nat → List Statement → Prop where
  | done : Steps p counter limit stride stop stop [] []
  | jump : p.code[pc]? = some (.jump next) → Steps p counter limit stride next stop pcs ss →
      Steps p counter limit stride pc stop pcs ss
  | cons : Step p counter limit stride pc next s → Steps p counter limit stride next stop pcs ss →
      Steps p counter limit stride pc stop (pc::pcs) (s::ss)

theorem Step.readFits (step : Step p counter limit stride pc next (.read d v layout)) :
    (p.decl.args[v]?).any (·.ty == .bytes) = true ∧ layout.bytes = stride.toNat := by
  simpa [readsFit] using step.reads

theorem Steps.member (steps : Steps p counter limit stride first stop pcs body) (h : s ∈ body) :
    ∃ pc ∈ pcs, ∃ next, Step p counter limit stride pc next s := by
  induction steps with
  | done => contradiction
  | jump _ _ ih => exact ih h
  | cons step _ ih =>
    rcases List.mem_cons.mp h with rfl | tail
    · exact ⟨_,List.mem_cons_self,_,step⟩
    · obtain ⟨pc,member,next,atPC⟩ := ih tail
      exact ⟨pc,List.mem_cons_of_mem _ member,next,atPC⟩

private def readBody (p : CheckedProc) (counter limit : Nat) (stride : UInt64) (stop : Nat) :
    (pc fuel : Nat) → Option { row : List Nat × List Statement // Steps p counter limit stride pc stop row.1 row.2 }
  | pc, fuel => do
    if atStop : pc = stop then return ⟨([],[]),atStop ▸ .done⟩
    let fuel + 1 := fuel | none
    match edge : p.code[pc]? with
    | some (.jump next) =>
      let tail ← readBody p counter limit stride stop next fuel
      return ⟨tail.val,.jump edge tail.property⟩
    | some (.step op yes no) =>
      match recognized : statement? counter op with
      | some s =>
        if allowed : s.dst ≠ counter ∧ s.dst ≠ limit ∧ localWord p s.dst ∧ readsFit p stride s then
          let tail ← readBody p counter limit stride stop yes fuel
          let step : Step p counter limit stride pc yes s := {
            edge := ⟨no,by rw [statement_source recognized]; exact edge⟩
            counterUnchanged := allowed.1, limitUnchanged := allowed.2.1
            wordLocal := allowed.2.2.1, reads := allowed.2.2.2 }
          return ⟨(pc::tail.val.1,s::tail.val.2),.cons step tail.property⟩
        else none
      | none => none
    | _ => none

structure Loop (p : CheckedProc) where
  header : Nat
  first : Nat
  finish : Nat
  advance : Nat
  latch : Nat
  counter : Nat
  limit : Nat
  stride : UInt64
  body : List Statement
  pcs : List Nat
  views : List Nat
  headerEdge : p.code[header]? = some (.step (.cmp .le (.reg counter) (.reg limit)) first finish)
  advanceEdge : ∃ no, WordUpdate.At p advance counter stride latch no
  latchEdge : p.code[latch]? = some (.jump header)
  positive : stride ≠ 0
  steps : Steps p counter limit stride first advance pcs body
  guardedViews : views = (body.filterMap Statement.view?).eraseDups

private def at? (p : CheckedProc) (low : List Nat) (region : Loops.Region) : Option (Loop p) := do
  let header := region.header
  match head : p.code[header]? with
  | some (.step (.cmp .le (.reg counter) (.reg limit)) first finish) =>
    guard (counter != limit && localWord p counter)
    let [latch] := region.latches.toList | none
    match back : p.code[latch]? with
    | some (.jump target) =>
      if closes : target = header then
        for pc in region.members do
          if let some update := WordUpdate.read? p pc then
            if shape : update.slot = counter ∧ update.yes = latch ∧ update.delta ≠ 0 then
              let row ← readBody p counter limit update.delta pc first region.members.size
              let views := (row.val.2.filterMap Statement.view?).eraseDups
              guard (2 ≤ views.length && row.val.2.any fun stmt => low.contains stmt.dst)
              return {
                header, first, finish, advance := pc, latch, counter, limit
                stride := update.delta, body := row.val.2, pcs := row.val.1, views
                headerEdge := head, advanceEdge := ⟨update.no,by simpa [shape.1,shape.2.1] using update.atPC⟩
                latchEdge := closes ▸ back, positive := shape.2.2, steps := row.property, guardedViews := rfl }
      none
    | _ => none
  | _ => none

def select (p : CheckedProc) (low : List Nat) (info : Loops.Info p) : List (Loop p) :=
  if low.isEmpty then [] else info.regions.toList.filterMap (at? p low)

end Vive.Core.StripLoop
