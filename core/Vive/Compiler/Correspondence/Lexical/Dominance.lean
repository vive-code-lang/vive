-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Layout
import Vive.Compiler.Correspondence.Lexical.Measured
import Vive.Compiler.Correspondence.Lexical.AccessSteps
import Vive.Compiler.Correspondence.Homes

/-! Propagate comparisons whose operand places retain their values.
    At a join a fact must hold on every incoming path. This recovers
    checks discharged by earlier branches across lexical boundaries. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference
namespace Dominance

structure Guard where
  cmp : Cmp
  left : Arg
  right : Arg
  pass : Bool
  deriving DecidableEq, Inhabited

def Guard.holds (g : Guard) (s : Slots) :=
  ∃ x y, readArg s g.left = .ok x ∧ readArg s g.right = .ok y ∧ g.cmp.eval x y = g.pass

private def kept (op : Op) : Arg → Bool
  | .lit _ => true
  | .reg i => Frame.Homes.stable op i

private theorem same (ok : kept op a) (h : ∀ i, Frame.Homes.stable op i → t[i]? = s[i]?) :
    readArg t a = readArg s a := by
  cases a with
  | lit _ => rfl
  | reg i => simp [readArg,liveAt,h i ok]

inductive Item where
  | guard (g : Guard)
  | length (dst src : Nat)
  deriving DecidableEq, Inhabited

def Item.holds (item : Item) (s : Slots) : Prop := match item with
  | .guard g => g.holds s
  | .length dst src => ∀ b w, s[src]? = some (some (.byteView b)) → s[dst]? = some (some (.word w)) → w = b.length.toUInt64

private def Item.kept (op : Op) : Item → Bool
  | .guard g => Dominance.kept op g.left && Dominance.kept op g.right
  | .length dst src => Frame.Homes.stable op dst && Frame.Homes.stable op src

private theorem length_here (ran : runOp policy s mem (.len dst src) = .ok out) :
    (Item.length dst src).holds out.slots := by
  intro b w hv hw
  by_cases eq : src = dst
  · rw [eq,hw] at hv; cases hv
  have before := Frame.Homes.sameSlot (i := src) ran (by simp [Frame.Homes.stable,Range.preservesSlot,Range.writtenSlots,eq,Ne.symm eq])
  rw [before] at hv
  have live : liveAt s src = .ok (.byteView b) := by simp [liveAt,hv]
  have r := Access.length_step (policy := policy) (mem := mem) (dst := dst) (d := .bytes b) live
  cases Except.ok.inj (ran.symm.trans r)
  change (s.set! dst (some (.word b.length.toUInt64)))[dst]? = _ at hw
  have inside : dst < s.size := by simpa using (Array.getElem?_eq_some_iff.mp hw).1
  simpa [inside,Array.set!_eq_setIfInBounds] using hw.symm

abbrev Batch := List Item

def Batch.valid (gs : Batch) (s : Slots) := ∀ g ∈ gs, g.holds s

private def preserved (op : Op) (gs : Batch) : Batch :=
  gs.filter (Item.kept op)

private theorem preserve (h : Batch.valid gs s) (ok : ∀ i, Frame.Homes.stable op i → t[i]? = s[i]?) :
    (preserved op gs).valid t := by
  intro g hg
  obtain ⟨hit,stay⟩ := List.mem_filter.mp hg
  have known := h g hit
  cases g with
  | guard test =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp stay
    simpa only [Item.holds,Guard.holds,same left ok,same right ok] using known
  | length dst src =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp stay
    simpa only [Item.holds,ok dst x,ok src y] using known

private def advance (op : Op) (pass : Bool) (gs : Batch) : Batch :=
  match op with
  | .cmp cmp x y => .guard ⟨cmp,x,y,pass⟩::gs
  | .len dst src => .length dst src :: preserved op gs
  | _ => preserved op gs

private theorem run (h : Batch.valid gs s) (ok : runOp policy s mem op = .ok out) :
    (advance op out.ok gs).valid out.slots := by
  unfold advance; split
  · obtain ⟨x,read,next⟩ := Result.bind_ok ok
    obtain ⟨y,r,finish⟩ := Result.bind_ok next
    cases finish
    exact List.forall_mem_cons.mpr ⟨⟨x,y,read,r,rfl⟩,h⟩
  · exact List.forall_mem_cons.mpr ⟨length_here ok,preserve h (fun _ a => Frame.Homes.sameSlot ok a)⟩
  · exact preserve h (fun _ a => Frame.Homes.sameSlot ok a)

private def edges (q : CheckedProc) (pc : Nat) (gs : Batch) : List (Nat × Batch) :=
  match q.code[pc]? with
  | some (.jump j) => [(j,gs)]
  | some (.step op y n) => [(y,advance op true gs),(n,advance op false gs)]
  | _ => []

private theorem edge {q : CheckedProc} (src : q.code[pc]? = some (.step op y n)) (pass : Bool)
    (ok : (advance op pass gs).valid slots) :
    ∃ r, (if pass then y else n,r) ∈ edges q pc gs ∧ Batch.valid r slots :=
  ⟨_,by cases pass <;> simp [edges,src],ok⟩

private theorem step (h : Batch.valid gs s) (r : RawStep q policy pc s j t) :
    ∃ g, (j,g) ∈ edges q pc gs ∧ Batch.valid g t := by
  cases r with
  | jump a => exact ⟨_,by simp [edges,a],h⟩
  | op a ran => exact edge a _ (run h ran)
  | denied a allowed =>
    apply edge a false
    rename_i op yes
    have kept_ := preserve (op := op) h (t := s) (fun _ _ => rfl)
    cases allowed <;> exact kept_
  | scheduled a observed =>
    apply edge a _
    have kept_ := preserve h (fun _ stay => Frame.Homes.sameScheduled observed stay)
    cases observed <;> exact kept_
  | windowRefused a => exact edge a false (preserve h (fun _ _ => rfl))
  | call a response out =>
    refine edge a response (preserve h ?_)
    intro i ok
    exact Range.call_other _ _ _ _ (by simpa [Frame.Homes.stable] using ok)

private def join (a b : Batch) : Batch := if a == b then b else a.filter b.contains

private theorem merge (ok : join a b == a) (valid : Batch.valid b s) : Batch.valid a s := by
  rw [←eq_of_beq ok]; unfold join; split
  · exact valid
  · intro g hit
    exact valid g (List.contains_iff_mem.mp (List.mem_filter.mp hit).2)

structure Plan (q : CheckedProc) where
  table : Array (Option Batch)
  sound : ∀ {policy start pc s}, Analysis.Visit (RawStep q policy) start pc s →
    Batch.valid (table[pc]?.join.getD []) s

def empty (q : CheckedProc) : Plan q := ⟨#[],fun _ => by simp [Batch.valid]⟩

def infer (q : CheckedProc) : Plan q :=
  match h : Analysis.forward q.code.size [] join (edges q) with
  | none => empty q
  | some table => ⟨table,fun path => by
    obtain ⟨gs,hit,valid⟩ := Analysis.closed_facts_on_visit (meaning := Batch.valid)
      (Analysis.forward_closed h) (by simp [Batch.valid]) (fun eq v => merge eq v) (fun a b => step a b) path
    rw [show table[_]?.join = some gs from hit]; exact valid⟩

private def applyGuard (s : State) (g : Guard) :=
  match s.bank.arg g.left, s.bank.arg g.right with
  | some x,some y =>
    let t := Test.ofCmp g.cmp x y
    s.observe (if g.pass then t else t.other)
  | _,_ => s

private theorem applied (h : State.Valid s v slots width) (r : Guard.holds g slots) :
    (applyGuard s g).Valid v slots width := by
  unfold applyGuard; split
  · rename_i x y a b
    obtain ⟨l,r,left,right,cmp⟩ := r
    rw [Bank.read h.bank a] at left
    rw [Bank.read h.bank b] at right
    cases left; cases right
    apply h.observe
    cases e : g.pass <;> simp [e,Test.holds_other,Test.holds_cmp,cmp]
  · exact h

private def applyItem (s : State) : Item → State
  | .guard g => applyGuard s g
  | .length dst src =>
    match s.bank src, s.bank.get dst with
    | .borrow n .bytes, some t => s.measure n t
    | _,_ => s

private theorem measured (h : State.Valid s v slots width) (r : Item.holds g slots) :
    (applyItem s g).Valid v slots width := by
  cases g with
  | guard test => exact applied h r
  | length dst src =>
    simp only [applyItem]
    split <;> try exact h
    rename_i name word a b
    have got := h.bank src
    rw [a] at got
    obtain ⟨d,env,kind,view⟩ := got
    cases d with
    | words _ => cases kind
    | bytes v => exact h.measure env (r v _ view (Bank.value h.bank b))

def collect (s : State) (gs : Batch) := gs.foldr (fun g t => applyItem t g) s

private theorem collected (h : State.Valid s v slots width) (ok : Batch.valid gs slots) :
    (collect s gs).Valid v slots width := by
  induction gs with
  | nil => exact h
  | cons g gs ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp ok
    exact measured (ih r) l

def Plan.use (p : Plan q) (pc : Nat) (s : State) := collect s (p.table[pc]?.join.getD [])

theorem Plan.established (p : Plan q) (path : Analysis.Visit (RawStep q policy) start pc slots)
    (s : State.Valid state v slots width) : (p.use pc state).Valid v slots width :=
  collected s (p.sound path)

end Dominance

end Vive.Compiler.Correspondence.Lexical
