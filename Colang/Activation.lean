import Colang.System

/-! An optional call ABI for the common language. Ordinary System banks retain
    their explicit, transferable save stacks. A private operand stack belongs
    to an activation. Calls, tail transfers and both forked children enter with
    empty private stacks. Only words may be saved privately. -/
namespace Colang.Activation

open Colang.Language
open Colang.System (Ctx Word)

inductive Op where
  | system (op : System.Op)
  | push (value : System.Arg)
  | pop (dst : Nat)
  | discard
  deriving Repr

inductive Cut where
  | call (width : Nat)
  | fork (width : Nat)
  deriving Repr

def Cut.width : Cut → Nat
  | .call n | .fork n => n

abbrev Stack := List Word

structure State where
  rows : System.State
  locals : Stack := []
  /-- Fork has two runnable children and no suspended caller node. The left
      child carries the return continuation where primitives cannot inspect it. -/
  sealed : List Stack := []
  deriving Repr

def initial (width : Nat) : State := ⟨System.initial width, [], []⟩

private def checkOp (op : Op) (t : Ctx) : Option (Option Ctx × Option Ctx) :=
  match op with
  | .system op => System.checkOp op t
  | .push a => if a.typed t then some (some t, none) else none
  | .pop dst => if System.writable t dst then some (some (t.set dst .word), some t) else none
  | .discard => some (some t, none)

def rules : Rules Ctx Op Cut where
  prim := checkOp
  split k := System.divide k.width
  join _ a b := some (a ++ b)
  fits := (· == ·)

private def exec (op : Op) (s : State) (env : Bool) : Option (Bool × State) := do
  match op with
  | .system op =>
    let (b, rows) ← System.exec op s.rows env
    return (b, {s with rows})
  | .push a => return (true, {s with locals := (← a.eval s.rows) :: s.locals})
  | .pop dst =>
    if !System.writable (System.shape s.rows) dst then none
    else match s.locals with
    | [] => return (false, s)
    | v :: rest => return (true, {s with rows := System.putWord s.rows dst v, locals := rest})
  | .discard => return (true, {s with locals := []})

private def parts (cut : Cut) (s : State) (l r : System.State) : State × State :=
  match cut with
  | .call _ => (⟨l, [], []⟩, ⟨r, s.locals, s.sealed⟩)
  | .fork _ => (⟨l, [], s.locals :: s.sealed⟩, ⟨r, [], []⟩)

private def rejoin (cut : Cut) (l r : State) : State :=
  match cut with
  | .call _ => ⟨l.rows ++ r.rows, r.locals, r.sealed⟩
  | .fork _ => ⟨l.rows ++ r.rows, l.sealed.headD [], l.sealed.tail⟩

def runtime : Runtime State Op Cut Bool Unit where
  prim op s _ e := (exec op s e).map fun (b, s) => .next b s ()
  split k s := (System.divide k.width s.rows).map fun (l, r) => parts k s l r
  join k l r := some (rejoin k l r)

structure Territory where
  banks : List Nat
  sealed : List Stack

/-- The hidden continuation is an exact invariant of every runnable subtree. -/
private def family (k : Cut) (d a b : Territory) : Prop :=
  System.Family k.width d.banks a.banks b.banks ∧ match k with
  | .call _ => a.sealed = [] ∧ b.sealed = d.sealed
  | .fork _ => (∃ locals, a.sealed = locals :: d.sealed) ∧ b.sealed = []

def model : Model Territory Ctx State Cut Unit where
  rep d t x _ := System.Rep d.banks t x.rows ∧ x.sealed = d.sealed
  world _ := True
  family := family
  acts _ _ _ := True
  tolerates _ _ _ := True

private theorem primitive {op t outs} {d : Territory} {x : State} {env} (admit : checkOp op t = some outs)
    (rep : System.Rep d.banks t x.rows) (hidden : x.sealed = d.sealed) :
    ∃ b y u, exec op x env = some (b,y) ∧ pick outs b = some u ∧
      System.Rep d.banks u y.rows ∧ y.sealed = d.sealed := by
  cases op with
  | system op =>
    obtain ⟨b, rows, u, ran, chosen, good⟩ := System.primitive_sound rep op env admit
    exact ⟨b, {x with rows}, u, by simp [exec, ran], chosen, good, hidden⟩
  | push a =>
    simp [checkOp] at admit
    obtain ⟨typed, rfl⟩ := admit
    obtain ⟨v, read⟩ : ∃ v, a.eval x.rows = some v := by
      cases a with
      | lit v => exact ⟨v, rfl⟩
      | reg i => exact rep.wordAt (by simpa [System.Arg.typed] using typed)
    exact ⟨true, {x with locals := v :: x.locals}, _, by simp [exec, read], rfl, rep, hidden⟩
  | pop dst =>
    simp [checkOp] at admit
    obtain ⟨write, rfl⟩ := admit
    have atRun := rep.typed ▸ write
    cases saved : x.locals with
    | nil => exact ⟨false, x, _, by simp [exec, atRun, saved], rfl, rep, hidden⟩
    | cons v rest =>
      exact ⟨true, {x with rows := System.putWord x.rows dst v, locals := rest}, _,
        by simp [exec, atRun, saved], rfl, rep.setWord write v, hidden⟩
  | discard =>
    cases admit
    exact ⟨true, {x with locals := []}, _, rfl, rfl, rep, hidden⟩

theorem laws : Laws rules runtime model where
  widen := by
    intro d t u x g fit rep
    have eq : t = u := by simpa [rules] using fit
    exact eq ▸ rep
  refl _ _ := trivial
  stable _ rep := rep
  descend _ _ := ⟨trivial, trivial⟩
  left _ _ := ⟨trivial, trivial⟩
  right _ _ := ⟨trivial, trivial⟩
  primitive := by
    intro op t outs d x g e admit rep _
    obtain ⟨b,y,u,ran,chosen,good,hidden⟩ := primitive (env := e) admit rep.1 rep.2
    exact .inr ⟨b,y,(),u,by simp [runtime, ran],chosen,⟨good,hidden⟩,trivial,trivial⟩
  partition := by
    intro k d t lt vt x g split rep _
    obtain ⟨l,r,a,b,ran,bankSplit,hl,hr⟩ :=
      System.Rep.partition (k := k.width) (g := ()) split rep.1 trivial
    change System.divide k.width x.rows = some (l,r) at ran
    cases k with
    | call n =>
      exact ⟨⟨l,[],[]⟩,⟨r,x.locals,x.sealed⟩,⟨a,[]⟩,⟨b,d.sealed⟩, by simp [runtime, ran, parts],
        ⟨bankSplit,rfl,rfl⟩,⟨hl,rfl⟩,⟨hr,rep.2⟩⟩
    | fork n =>
      exact ⟨⟨l,[],x.locals :: x.sealed⟩,⟨r,[],[]⟩,⟨a,x.locals :: d.sealed⟩,⟨b,[]⟩, by simp [runtime, ran, parts],
        ⟨bankSplit,⟨x.locals,rfl⟩,rfl⟩,⟨hl,congrArg (x.locals :: ·) rep.2⟩,⟨hr,rfl⟩⟩
  recombine := by
    intro k d a b l v t x y g join fam hx hy _
    obtain ⟨rows,ran,good⟩ :=
      System.Rep.recombine (k := k.width) (g := ()) join fam.1 hx.1 hy.1 trivial
    obtain rfl : x.rows ++ y.rows = rows := Option.some.inj ran
    cases k with
    | call n =>
      exact ⟨_,rfl,good,hy.2.trans fam.2.2⟩
    | fork n =>
      obtain ⟨saved,h⟩ := fam.2.1
      exact ⟨_,rfl,good,by change x.sealed.tail = d.sealed; rw [hx.2, h]; rfl⟩

/-- Every caller stack and outer continuation produces exactly the same callee
    input for fixed argument rows. Recursive depth does not occur in this rule. -/
theorem call_input_private (rows : System.State) (n : Nat) (a b : Stack) (x y : List Stack) :
    (runtime.split (.call n) ⟨rows,a,x⟩).map Prod.fst =
    (runtime.split (.call n) ⟨rows,b,y⟩).map Prod.fst := by
  cases divide : System.divide n rows with
  | none => simp [runtime, Cut.width, divide]
  | some pair => obtain ⟨l,r⟩ := pair; simp [runtime, Cut.width, divide, parts]

/-- An ordinary or private primitive produces the same outcome and public
    state for any choice of hidden continuation. -/
theorem hidden_primitive (op : Op) (x : State) (hidden : List Stack) (env : Bool) :
    runtime.prim op {x with sealed := hidden} () env =
    (runtime.prim op x () env).map (fun effect => match effect with
      | .wait => .wait
      | .next b y g => .next b {y with sealed := hidden} g) := by
  cases op with
  | system op =>
    cases ran : System.exec op x.rows env with
    | none => simp [runtime, exec, ran]
    | some p => obtain ⟨b,rows⟩ := p; simp [runtime, exec, ran]
  | push a => cases read : a.eval x.rows <;> simp [runtime, exec, read]
  | pop dst =>
    cases write : System.writable (System.shape x.rows) dst <;> cases stack : x.locals <;>
      simp [runtime, exec, write, stack]
  | discard => rfl

theorem call_starts_empty {parent child frame : State}
    (part : runtime.split (.call n) parent = some (child,frame)) :
    child.locals = [] ∧ child.sealed = [] ∧ frame.locals = parent.locals ∧ frame.sealed = parent.sealed := by
  cases hd : System.divide n parent.rows with
  | none => simp [runtime, Cut.width, hd] at part
  | some pair =>
    obtain ⟨l,r⟩ := pair
    obtain ⟨rfl,rfl⟩ := (by simpa [runtime,Cut.width,hd,parts] using part :
      State.mk l [] [] = child ∧ State.mk r parent.locals parent.sealed = frame)
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem fork_starts_empty {parent left right : State}
    (part : runtime.split (.fork n) parent = some (left,right)) :
    left.locals = [] ∧ right.locals = [] ∧ left.sealed = parent.locals :: parent.sealed ∧ right.sealed = [] := by
  cases hd : System.divide n parent.rows with
  | none => simp [runtime, Cut.width, hd] at part
  | some pair =>
    obtain ⟨l,r⟩ := pair
    obtain ⟨rfl,rfl⟩ := (by simpa [runtime,Cut.width,hd,parts] using part :
      State.mk l [] (parent.locals :: parent.sealed) = left ∧ State.mk r [] [] = right)
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- On either exit and with arbitrary callee locals, this is the actual return
    step of the erased machine. The caller gets its original private words. -/
theorem return_private (p : Image Op Cut) (turn : Turn Bool) (proc yes no n : Nat)
    (frame child : State) (ok : Bool) :
    step runtime p turn (.calling proc yes no (.call n) frame (.returned ok child)) () =
    some (.active proc (pick (yes,no) ok) ⟨child.rows ++ frame.rows, frame.locals, frame.sealed⟩, ()) := rfl

/-- Until the child returns, a raw step only replaces the child. The machine
    keeps the whole suspended frame, including its private stack, verbatim. -/
theorem pending_call (p : Image Op Cut) (turn : Turn Bool) (proc yes no n : Nat)
    (frame : State) (child : Machine State Cut) (still : child.result? = none) :
    step runtime p turn (.calling proc yes no (.call n) frame child) () =
      (step runtime p turn child ()).map (fun (next, g) => (.calling proc yes no (.call n) frame next, g)) := by
  cases one : step runtime p turn child () with
  | none => simp [step,still,one]
  | some pair => obtain ⟨next,g⟩ := pair; simp [step,still,one]

/-- A fork exposes no private words to either worker. Once both finish, the
    reserved continuation in the left territory restores the parent's stack. -/
theorem fork_return (p : Image Op Cut) (turn : Turn Bool) (proc yes no n : Nat)
    (saved : Stack) (outer : List Stack) (l r : State) (bl br : Bool)
    (hidden : l.sealed = saved :: outer) :
    step runtime p turn (.joining proc yes no (.fork n) (.returned bl l) (.returned br r)) () =
    some (.active proc (pick (yes,no) (bl && br)) ⟨l.rows ++ r.rows, saved, outer⟩, ()) := by
  cases l
  cases hidden
  rfl

/-- The ordinary control syntax picks the ABI from the instruction. Every tail
    transfer and return discards private words, including a top-level return. -/
abbrev Source := Program Ctx Op Nat

private def lowerInstr (stub : Nat) : Instr Op Nat → Instr Op Cut × Option (Instr Op Cut)
  | .prim op y n => (.prim op y n, none)
  | .jump pc => (.jump pc, none)
  | .branch y n => (.branch y n, none)
  | .ret ok => (.prim .discard stub stub, some (.ret ok))
  | .call width f y n => (.call (.call width) f y n, none)
  | .fork width l r y n => (.fork (.fork width) l r y n, none)
  | .tail f => (.prim .discard stub stub, some (.tail f))

private abbrev Block (K : Type) := Ctx × Instr Op K

private def emitBlocks (stub : Nat) : List (Block Nat) → List (Block Cut) × List (Block Cut)
  | [] => ([], [])
  | (ctx,i) :: rest =>
    let (first, extra) := lowerInstr stub i
    let (body, stubs) := emitBlocks (stub + extra.toList.length) rest
    ((ctx,first) :: body, extra.toList.map (ctx, ·) ++ stubs)

def lowerProc (p : Proc Ctx Op Nat) : Proc Ctx Op Cut :=
  let (body, stubs) := emitBlocks p.blocks.length p.blocks
  ⟨p.entry, p.exits, body ++ stubs⟩

def lower (p : Source) := p.map lowerProc

def image (p : Source) := erase (lower p)

/-- Source branches cannot enter the generated tail stubs directly. -/
def destinations : Instr Op Nat → List Nat
  | .prim _ y n | .branch y n | .call _ _ y n | .fork _ _ _ y n => [y,n]
  | .jump pc => [pc]
  | .ret _ | .tail _ => []

def check (p : Source) :=
  (p.all fun f => f.blocks.all fun (_,i) =>
    (destinations i).all (· < f.blocks.length)) && Language.check rules (lower p)

theorem checked_destination {p : Source} (h : check p = true) (hp : proc ∈ p)
    (hb : block ∈ proc.blocks) (ht : target ∈ destinations block.2) : target < proc.blocks.length := by
  have hs := (Bool.and_eq_true_iff.mp h).1
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hs _ hp) _ hb) _ ht)

/-- Ordinary branches and continuations stay inside the public body. Only
    discard may jump outside it. Calls and forks use their respective cuts. -/
def bodyInstr (size : Nat) : Instr Op Cut → Bool
  | .prim .discard .. => true
  | .prim _ y n | .branch y n | .call (.call _) _ y n | .fork (.fork _) _ _ y n =>
    y < size && n < size
  | .jump pc => pc < size
  | _ => false

def stubInstr : Instr Op Cut → Bool
  | .tail _ | .ret _ => true
  | _ => false

private theorem lowerInstr_layout {i : Instr Op Nat} (h : (destinations i).all (· < size) = true) (stub : Nat) :
    bodyInstr size (lowerInstr stub i).1 = true ∧ (lowerInstr stub i).2.toList.all stubInstr = true := by
  cases i with
  | prim op y n => cases op <;> simp_all [destinations,lowerInstr,bodyInstr]
  | jump | branch | call | fork | tail | ret => simp_all [destinations,lowerInstr,bodyInstr,stubInstr]

private theorem emit_layout (xs : List (Block Nat)) (stub : Nat)
    (h : xs.all (fun b => (destinations b.2).all (· < size)) = true) :
    (emitBlocks stub xs).1.length = xs.length ∧
      (emitBlocks stub xs).1.all (fun b => bodyInstr size b.2) = true ∧
      (emitBlocks stub xs).2.all (fun b => stubInstr b.2) = true := by
  induction xs generalizing stub with
  | nil => simp [emitBlocks]
  | cons block rest ih =>
    obtain ⟨ctx,i⟩ := block
    obtain ⟨hi,ht⟩ := Bool.and_eq_true_iff.mp h
    have part := lowerInstr_layout hi stub
    cases built : lowerInstr stub i with
    | mk first extra =>
      rw [built] at part
      have next := ih (stub + extra.toList.length) ht
      cases extra <;> simp_all [emitBlocks,built] <;> exact next

/-- This all-program layout theorem closes the actual stub-aliasing example.
    The public prefix has the original length. Every remaining instruction
    exits or transfers, and can only be reached after a stack discard. -/
theorem checked_layout {p : Source} (h : check p = true) (hp : proc ∈ p) :
    ∃ body stubs, (lowerProc proc).blocks = body ++ stubs ∧ body.length = proc.blocks.length ∧
      body.all (fun b => bodyInstr proc.blocks.length b.2) = true ∧
      stubs.all (fun b => stubInstr b.2) = true := by
  have closed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 _ hp
  exact ⟨_,_,rfl,emit_layout proc.blocks proc.blocks.length closed⟩

/-- All admitted executions of the optional ABI preserve ordinary bank custody
    and the exact opaque continuation, for all finite schedules. -/
theorem checked_run {p : Source} (ok : check p = true)
    (found : (lower p)[f]? = some proc) (rep : model.rep d proc.entry x ())
    (schedule : List (Turn Bool)) :
    ∃ t, run runtime (image p) (.active f 0 x) () schedule = some (t,()) ∧
      Typed rules model (lower p) d () proc.exits t ∧
      ∀ b y, t.result? = some (b,y) → System.Rep d.banks (pick proc.exits b) y.rows ∧ y.sealed = d.sealed := by
  obtain ⟨t,g,ran,typed,_,done_⟩ :=
    Language.checked_run laws (Bool.and_eq_true_iff.mp ok).2 found rep trivial schedule
  cases g
  exact ⟨t,ran,typed,done_⟩

end Colang.Activation
