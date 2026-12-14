-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Shared.Compact

/-! Transfer between the immutable prefix and compaction at the first duplicate. -/
namespace Vive.Core.Reference.Library.VectorDedup.Shared
open Machine
open Adjacent (edge routed resumeEdge)

abbrev Input := Residents

def Input.reply (i : Input) (a : State) (pos : Option Nat := none) : Slots :=
  #[some i.ref,some a.policy,position pos]

def Input.start (i : Input) (s : State) (pos : Option Nat) (loan : Bool) (size : Option UInt64 := none) : Slots :=
  #[some i.vector,some s.policy,none,none,none,none,if loan then some i.ref else none,position pos,
    size.map Value.word,none,none,none,none]

def Input.resume (i : Input) (q : CheckedProc) (a : State) (pos : Option Nat) : Frame :=
  ⟨q,if pos.isSome then 49 else 50,i.start a pos true⟩

def Input.layout (i : Input) (kept : List Value) : Compact.Layout :=
  ⟨i.cap,kept.length.toUInt64,i.items.length.toUInt64⟩

namespace Resume
variable (g : Certificate p q) (i : Input) (a : State)

private theorem end_ (pos : Option Nat) : runOp pol (i.start a pos true) a.memory (.endLoans [6]) =
    .ok ⟨true,i.start a pos false,a.memory⟩ := rfl

include g

theorem rejected : Returns p pol 2 (i.resume q a none) a.memory false (slots i.cap i.items a) a.memory :=
  ⟨_,(step (g.body.site 50) (end_ i a none)).trans (ret (g.body.site 8)),rfl⟩

theorem position {cut : Nat} (fits : cut < UInt64.size)
    (tail_ : Returns p pol fuel ⟨q,if cut < i.items.length then 4 else 48,
        i.start a (some cut) false (some i.items.length.toUInt64)⟩ a.memory ok out m) :
    Returns p pol (fuel+3) (i.resume q a (some cut)) a.memory ok out m := by
  let t := i.start a (some cut) false (some i.items.length.toUInt64)
  have len : runOp pol (i.start a (some cut) false) a.memory (.len 8 0) = .ok ⟨true,t,a.memory⟩ := rfl
  have cmp : runOp pol t a.memory (.cmp .lt (.reg 7) (.reg 8)) =
      .ok ⟨decide (cut < i.items.length),t,a.memory⟩ := by rw [←cmp_lt fits i.fit];rfl
  have after_ : Returns p pol fuel ⟨q,if decide (cut < i.items.length) then 4 else 48,t⟩ a.memory ok out m := by
    simpa only [decide_eq_true_eq] using tail_
  exact (((after_.before (step (g.body.site 3) cmp)).before (step (g.body.site 2) len)).before
    (step (g.body.site 49) (end_ i a _)))

theorem exhausted : Returns p pol 4 (i.resume q a (some i.items.length)) a.memory true
    (slots i.cap i.items a) a.memory := by
  apply position (fuel:=1) g i a i.fit
  rw [if_neg (Nat.lt_irrefl _)]
  exact ⟨_,ret (g.body.site 48),rfl⟩

/-- Start at settlement of the duplicate already compared by the scan. -/
theorem duplicate (kept : List Value) (present : i.items = kept ++ x::y::xs)
    (tail_ : Returns p pol fuel ⟨q,40,(i.layout kept).pair a ⟨kept.toArray,0,x,xs⟩ y⟩ a.memory ok out m) :
    Returns p pol (fuel+9) (i.resume q a (some kept.length)) a.memory ok out m := by
  have small : kept.length < i.items.length := by simp [present]
  have fit := Nat.lt_trans small i.fit
  let l := i.layout kept
  let c := Core.Compaction.mk kept.toArray 0 (x::y::xs)
  let s := i.start a (some kept.length) false (some l.size)
  let t := l.frame a c
  let u := l.live a ⟨kept.toArray,0,x,y::xs⟩
  have partition : Core.Compaction.startAt i.items.toArray kept.length = c := by
    simp [Core.Compaction.startAt,present,c]
  have open_ : runOp pol s a.memory (.compactOpen 3 0 (.reg 7)) = .ok ⟨true,t,a.memory⟩ := by
    rw [compactOpen_at _ _ _ _ _ i.cap i.items.toArray _ kept.length.toUInt64 rfl rfl,
        UInt64.toNat_ofNat_of_lt' fit,if_pos (by simpa using Nat.le_of_lt small),partition]
    rfl
  have earlier : runOp pol t a.memory (.compactNext 3 4) = .ok ⟨true,u,a.memory⟩ := rfl
  have later : runOp pol u a.memory (.compactNext 3 5) =
      .ok ⟨true,l.pair a ⟨kept.toArray,0,x,xs⟩ y,a.memory⟩ := rfl
  apply position (fuel:=fuel+6) g i a fit
  rw [if_pos small]
  have skip := (tail_.before (jump (g.body.site 37))).before (jump (g.body.site 10))
  have pair_ := (skip.before (step (g.body.site 9) later)).before (jump (g.body.site 6))
  exact (pair_.before (step (g.body.site 5) earlier)).before (step (g.body.site 4) open_)

end Resume

namespace Prefix

def pc (side : Bool) := if side then 22 else 8
def prev (side : Bool) := if side then 4 else 3
def local_ (i : Input) (s : State) (j : Nat) (side : Bool) (x y : Option Value := none)
    (flag : Option UInt64 := none) : Slots :=
  #[some i.ref,some s.policy,none,if side then y else x,if side then x else y,flag.map Value.word,word j.toUInt64]

variable (g : Certificate p q) (i : Input)

def entry (i : Input) (a : State) (j : Nat) (side : Bool) (x : Value) :=
  local_ i a j side (view x)

theorem lend (present : i.items = kept ++ x::xs) (side : Bool) :
    let j := kept.length+1
    runOp pol (entry i a j side x) a.memory (.borrowCell (prev (!side)) 0 (.reg 6)) =
      .ok ⟨!xs.isEmpty,local_ i a j side (view x) (xs.head?.map Value.reference),a.memory⟩ := by
  intro j
  obtain ⟨fit,cell⟩ := i.next present
  change i.items[j]? = xs.head? at cell
  rw [borrow i (j:=j) rfl rfl fit,cell]
  cases side <;> cases xs <;> rfl

theorem site (side : Bool) :
    g.seek.proc.code[pc side]? = some (.step (.borrowCell (prev (!side)) 0 (.reg 6)) (pc side+1) (pc side-2)) := by
  cases side <;> exact g.scan.site _

theorem compare (side : Bool) (present : i.items = kept ++ x::y::xs)
    (r : g.h.compared pol a y x b flag n)
    (rest : Returns p pol fuel ⟨g.seek.proc,if flag.isSome then pc side+5 else pc side+2,
       local_ i b (kept.length+1) side (view x) (view y) flag⟩ b.memory tag out after) :
    Returns p pol (n+fuel+2) ⟨g.seek.proc,pc side,entry i a (kept.length+1) side x⟩ a.memory tag out after := by
  let j := kept.length+1
  let args := [1,prev (!side),prev side,5]
  let s := local_ i a j side (view x) (view y)
  let t := local_ i b j side (view x) (view y) flag
  have pass : (args.map fun k => s[k]!).toArray = loans a y x := by cases side <;> rfl
  have back : restoreArgs s args (loans b y x flag) = t := by cases side <;> rfl
  have called : g.seek.proc.code[pc side+1]? = some (.step (.call g.h.compare.name [] args [])
      (pc side+5) (edge g.h.mayReject (pc side+5) (pc side+2))) := by cases side <;> exact g.scan.site _
  have next := g.h.compare.call called pass r.2 (Nat.le_refl 4) back (resumeEdge r.1 rest)
  have taken := lend (pol:=pol) (a:=a) i present side
  exact (next.before (step (site g side) taken)).extend (by omega)

end Prefix

end Vive.Core.Reference.Library.VectorDedup.Shared
