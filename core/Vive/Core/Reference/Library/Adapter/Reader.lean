-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Words
import Vive.Core.IR.Comparison.Proof

/-! Follow an adapter through its actual local instructions and selected
    callees. A library supplies a proved summary for each loop and facts
    about its symbolic inputs. All other steps must be checked here. -/
namespace Vive.Core.Reference.Library.Adapter
open Machine
variable {I W V : Type}

abbrev Comparison (e : World I W V) (f : IR.Cmp) (a b : Number W) :=
  {result : Bool // ∀ x, f.eval ((e x).number a) ((e x).number b) = result}

abbrev Calculation (e : World I W V) (f : IR.Bin) (a b : Number W) :=
  {result : Number W // ∀ x, f.eval ((e x).number a) ((e x).number b) = (e x).number result}

/-- The offset is a machine word and the symbolic base is a natural number. -/
theorem word_sum (base : Nat) (offset : UInt64) : base.toUInt64 + offset = (base+offset.toNat).toUInt64 := by simp

abbrev Summarize (e : World I W V) (p : Checked) :=
  (proc : CheckedProc) → (s : Template W V) → (m : Nat) → Option (Summary e p (entry e proc s) m)

structure Reader (e : World I W V) (p : Checked) where
  /-- Extra passes for a loop whose trip count is fixed within this class of inputs. -/
  trips : Nat := 0
  compare : (f : IR.Cmp) → (a b : Number W) → Option (Comparison e f a b) := fun _ _ _ => none
  calculate : (f : IR.Bin) → (a b : Number W) → Option (Calculation e f a b) := fun _ _ _ => none
  primitive : (op : Op) → (s : Template W V) → (m : Nat) → Option (Effect e op s m) := fun _ _ _ => none
  worker : Summarize e p := fun _ _ _ => none
  window? : (s : Template W V) → (args : List Nat) → (windows : List CallWindow) →
    Option (Binding e s args windows) := fun _ _ _ => none

/-- An unsigned comparison against a literal and the interval that includes zero. -/
structure WordTest (f : IR.Cmp) (a b : Number W) where
  operand : Number W
  limit : UInt64
  edge : Bool
  sound : ∀ {V : Type} (e : Env W V), f.eval (e.number a) (e.number b) =
    if e.number operand ≤ limit then edge else !edge

def wordTest? (f : IR.Cmp) (a b : Number W) : Option (WordTest f a b) :=
  match a,b with
  | x,.lit k => (f.cut? k false).map fun c => ⟨x,c.limit,c.edge,fun e => c.sound (e.number x)⟩
  | .lit k,x => (f.cut? k true).map fun c => ⟨x,c.limit,c.edge,fun e => c.sound (e.number x)⟩
  | _,_ => none

namespace Reader
variable [DecidableEq W] [DecidableEq V] {e : World I W V} {p : Checked}

private def prepare? (r : Reader e p) (s : Template W V) (args : List Nat) :
    (windows : List CallWindow) → Option (Binding e s args windows)
  | [] => some (.whole e s args)
  | ws => r.window? s args ws

/-- The tests `x < y` and `y ≤ x` take opposite edges. Equality survives a swap. -/
private def dual : IR.Cmp → IR.Cmp | .eq => .eq | .lt => .le | .le => .lt

private def eitherOrder (r : Reader e p) (f : IR.Cmp) (a b : Number W) : Option (Comparison e f a b) :=
  r.compare f a b <|> do
    let ⟨v,eq⟩ ← r.compare (dual f) b a
    return ⟨if f == .eq then v else !v,fun x => by
      apply (IR.Cmp.edge_iff ..).mp
      have h := IR.WordRelation.flip_sound ((IR.Cmp.edge_iff ..).mpr (eq x))
      cases f <;> cases v <;> exact h⟩

private def equivalent (r : Reader e p) (f : IR.Cmp) (a b : Number W) : Option (Comparison e f a b) :=
  eitherOrder r f a b <|> do
    let z ← wordTest? f a b
    let via (g : IR.Cmp) (k : UInt64) : Option (Comparison e f a b) := do
      -- Both orientations of the input test were already tried.
      guard (g != if z.edge then f else dual f)
      let c ← g.cut? k false
      if match_ : c.limit = z.limit ∧ c.edge = true then
        let ⟨v,eq⟩ ← eitherOrder r g z.operand (.lit k)
        return ⟨if v then z.edge else !z.edge,fun x => by
          have h := (c.sound ((e x).number z.operand)).symm.trans (eq x)
          rw [match_.1,match_.2] at h
          rw [z.sound,←h]
          split <;> rfl⟩
      none
    -- Checking the interval rejects the wrapped successor of the largest word.
    via .eq 0 <|> via .le z.limit <|> via .lt (z.limit+1)

private def cmp (r : Reader e p) (f : IR.Cmp) (a b : Number W) : Option (Comparison e f a b) :=
  match a,b with
  | .lit x, .lit y => some ⟨f.eval x y, fun _ => rfl⟩
  | x,y =>
    if h : x = y then some ⟨f.eval 0 0, fun _ => by rw [h]; cases f <;> simp [IR.Cmp.eval]⟩
    else equivalent r f x y

/-- Retry with reversed symbolic operands only under the word operation's commutativity law. -/
private def transpose (r : Reader e p) (a b : Number W) : (f : IR.Bin) → Option (Calculation e f a b)
  | .add => flip _ UInt64.add_comm
  | .mul => flip _ UInt64.mul_comm
  | .band => flip _ UInt64.and_comm
  | .bor => flip _ UInt64.or_comm
  | .xor => flip _ UInt64.xor_comm
  | _ => none
where
  flip (f : IR.Bin) (comm : ∀ x y, f.eval x y = f.eval y x) : Option (Calculation e f a b) :=
    (r.calculate f b a).map fun c => ⟨c.val,fun x => (comm _ _).trans (c.property x)⟩

private def bin (r : Reader e p) (f : IR.Bin) (a b : Number W) : Option (Calculation e f a b) :=
  match a,b with
  | .lit x, .lit y => some ⟨.lit (f.eval x y), fun _ => rfl⟩
  | x,y => r.calculate f x y <|> transpose r x y f

def number (s : Template W V) (arg : Arg) : Option {n // s.number? arg = some n} :=
  match s.number? arg with
  | some n => some ⟨n,rfl⟩
  | none => none

def object (s : Template W V) (i : Nat) : Option {v // s.object? i = some v} :=
  match s.object? i with
  | some v => some ⟨v,rfl⟩
  | none => none

private def known : Symbol W V → Bool | .word _ | .object _ => true | _ => false

private def occupied? (s : Template W V) (i : Nat) : Option {v // s[i]? = some v ∧ known v} := do
  let ⟨v,hit⟩ ← s[i]?.attach
  if h : known v then return ⟨v,hit,h⟩
  none

omit [DecidableEq W] [DecidableEq V] in
private theorem live (a : Env W V) {s : Template W V} (h : s[i]? = some sym) (filled : known sym) :
    ∃ v, a.value sym = some v ∧ liveAt (a.slots s) i = .ok v := by
  cases sym with
  | vacant | saved _ => contradiction
  | word w => exact ⟨_,rfl,a.live h rfl⟩
  | object o => exact ⟨_,rfl,a.live h rfl⟩

private abbrev Integer (e : World I W V) (f : IntOp) (a b : Number W) :=
  {out : Option (Number W) // ∀ x, f.eval ((e x).number a) ((e x).number b) = out.map (e x).number}

private def orderKey? (r : Reader e p) (signed : Bool) (a : Number W) :
    Option {k : Number W // ∀ x, Order.key signed ((e x).number a) = (e x).number k} :=
  match signed with
  | false => some ⟨a,fun _ => rfl⟩
  | true => r.bin .xor a (.lit Order.sign)

private def relation? (r : Reader e p) (signed : Bool) (f : IR.Cmp) (a b : Number W) :
    Option (Integer e (Words.code (Words.relation f) (signed := signed)) a b) := do
  let ⟨u,hu⟩ ← r.orderKey? (Words.bias signed f) a
  let ⟨v,hv⟩ ← r.orderKey? (Words.bias signed f) b
  let ⟨ok,h⟩ ← r.cmp f u v
  return ⟨some (.lit (if ok then 1 else 0)),fun x => by rw [Words.compare,hu,hv,h];rfl⟩

private def arithmetic? (r : Reader e p) (f : IR.Bin) (a b : Number W)
    (calc_ : ∀ x, (Words.code op).eval ((e x).number a) ((e x).number b) =
      some (f.eval ((e x).number a) ((e x).number b))) : Option (Integer e (Words.code op) a b) := do
  let ⟨value,h⟩ ← r.bin f a b
  return ⟨some value,fun x => by rw [calc_,h];rfl⟩

private def below? (r : Reader e p) (a : Number W) (k : UInt64) :
    Option (PLift (∀ x, (e x).number a ≤ k)) := do
  let ⟨ok,h⟩ ← r.cmp .le a (.lit k)
  if yes : ok then return ⟨fun x => of_decide_eq_true ((h x).trans yes)⟩
  none

private def full? (r : Reader e p) (signed : Bool) (a : Number W) (fn : IntFn) (b : Number W) :
    Option (Integer e (Words.code fn (signed := signed)) a b) :=
  match signed,fn,b with
  | s,.eq,b => r.relation? s .eq a b
  | s,.lt,b => r.relation? s .lt a b
  | s,.le,b => r.relation? s .le a b
  | false,.band,b => r.arithmetic? .band a b fun _ => Words.band ..
  | false,.bor,b => r.arithmetic? .bor a b fun _ => Words.bor ..
  | false,.shiftR,.lit k =>
    if h : k.toNat < 64 then r.arithmetic? .shr a (.lit k) fun _ => Words.right _ k h else none
  | false,.shiftL,.lit k => do
    if h : k.toNat < 64 then
      let le ← r.below? a (18446744073709551615 >>> k)
      r.arithmetic? .shl a (.lit k) fun x => Words.left _ k h (le.down x)
    else none
  | false,.sub,b => do
    let ⟨v,difference⟩ ← r.bin .sub a b
    let ⟨ok,fits⟩ ← r.cmp .le b a
    return ⟨if ok then some v else none,fun x => by
      rw [Words.checkedSub,difference,fits]; cases ok <;> rfl⟩
  | false,.add,b => do
    let ⟨v,sum⟩ ← r.bin .add a b
    let k := match b with | .lit y => .lit (18446744073709551615-y) | _ => v
    let ⟨ok,fits⟩ ← r.cmp .le a k
    return ⟨if ok then some v else none,fun x => by
      have guard : (e x).number k = IR.Bin.add.eval ((e x).number a) ((e x).number b) ∨
          (e x).number k = 18446744073709551615-(e x).number b := by
        cases b
        · exact Or.inr rfl
        · exact Or.inl (sum x).symm
      rw [Words.checkedAdd _ _ _ guard,sum,fits]; cases ok <;> rfl⟩
  | _,_,_ => none

private def unsignedResult? (r : Reader e p) (signed : Bool) (fn : IntFn) (hi : Int) (a b : Number W) :
    Option (Integer e (Words.code fn hi signed) a b) :=
  match signed,fn with
  | false,.cast => do
    if h : 0 ≤ hi ∧ hi < 2^64 then
      let ⟨ok,fits⟩ ← r.cmp .le a (.lit hi.toNat.toUInt64)
      return ⟨if ok then some a else none,fun x => by
        rw [Words.cast _ _ _ h,show IR.Cmp.le.eval ((e x).number a) hi.toNat.toUInt64 = ok from fits x]
        cases ok <;> rfl⟩
    none
  | s,f => if h : hi = IntDomain.word.hi then h.symm ▸ r.full? s a f b else none

private def integer? (r : Reader e p) (f : IntOp) (a b : Number W) : Option (Integer e f a b) :=
  match f,a,b with
  | f,.lit x,.lit y =>
    some ⟨(f.eval x y).map Number.lit,fun _ => by change f.eval x y = _; cases f.eval x y <;> rfl⟩
  | ⟨fn,⟨src,.u64⟩,⟨⟨sign,.u64⟩,lo,hi⟩⟩,a,b => do
    if h : fn matches .bits | .set then
      return ⟨some a,fun _ => by cases fn <;> simp_all [IntOp.eval,IntRep.canonical,IntRep.encode_decode64]⟩
    if h : sign = false ∧ lo = 0 then
      let result ← r.unsignedResult? src fn hi a b
      return (by obtain ⟨rfl,rfl⟩ := h;exact result)
    none
  | _,_,_ => none

private def scalar? (r : Reader e p) (op : Op) (s : Template W V) (m : Nat) : Option (Effect e op s m) :=
  match op with
  | .scalar dst (.copy src) => do
    let ⟨sym,h,filled⟩ ← occupied? s src
    return ⟨true,s.set! dst sym,m,fun x => by
      obtain ⟨v,eq,got⟩ := live (e x) h filled
      simp only [runOp,scalarResult,got,bind,Except.bind,pure,Except.pure,Env.put,eq]⟩
  | .scalar dst (.boolSet b) =>
    some ⟨true,s.set! dst (.word (.lit (if b then 1 else 0))),m,fun _ => by simp only [Env.put];rfl⟩
  | .scalar dst (.wordOfBool i) => do
    let ⟨a,read⟩ ← number s (.reg i)
    return ⟨true,s.set! dst (.word a),m,fun x => by
      simp only [runOp,scalarResult,Env.arg _ read,Env.put,Env.value,bind,Except.bind,pure,Except.pure]⟩
  | .scalar dst (.boolXor i j) => do
    let ⟨a,ha⟩ ← number s (.reg i)
    let ⟨b,hb⟩ ← number s (.reg j)
    let ⟨ok,h⟩ ← r.cmp .eq a b
    return ⟨true,s.set! dst (.word (.lit (if ok then 0 else 1))),m,fun x => by
      have eq : ((e x).number a == (e x).number b) = ok := h x
      simp only [runOp,scalarResult,Env.arg _ ha,Env.arg _ hb,Env.put,Env.value,bind,Except.bind,pure,Except.pure,bne,eq]
      cases ok <;> rfl⟩
  | .scalar dst (.integer f lhs rhs) => do
    if out : f.dst ≠ IntDomain.octet then
      let ⟨a,ha⟩ ← number s lhs
      let ⟨b,hb⟩ ← number s rhs
      let ⟨v,hit⟩ ← r.integer? f a b
      return ⟨v.isSome,v.elim s (fun n => s.set! dst (.word n)),m,fun x => by
        cases v <;> simp only [Option.elim,Env.put,Env.value] <;>
          simp [runOp,scalarResult,Env.integer _ ha,Env.integer _ hb,hit,bind,Except.bind,pure,Except.pure,integerValue,out,word]⟩
    none
  | _ => none

/-- Check one local primitive using the symbolic inputs and library-specific facts. -/
@[nospecialize] def effect? (r : Reader e p) (op : Op) (s : Template W V) (m : Nat) :
    Option (Effect e op s m) := do
  match op with
  | .set dst arg =>
    let some ⟨a,h⟩ := number s arg | r.primitive (.set dst arg) s m
    return ⟨true,s.set! dst (.word a),m,fun x => by
      simp only [runOp,Env.arg _ h,Env.put,Env.value,bind,Except.bind,pure,Except.pure]⟩
  | .cmp f lhs rhs =>
    let ⟨a,h⟩ ← number s lhs
    let ⟨b,g⟩ ← number s rhs
    let ⟨ok,eq⟩ ← r.cmp f a b
    return ⟨ok,s,m,fun x => by
      simp only [runOp,Env.arg _ h,Env.arg _ g,eq x,bind,Except.bind,pure,Except.pure]⟩
  | .select f dst lhs rhs yes no =>
    let ⟨a,h⟩ ← number s lhs
    let ⟨b,g⟩ ← number s rhs
    let some ⟨ok,eq⟩ := r.cmp f a b | r.primitive (.select f dst lhs rhs yes no) s m
    let ⟨value,hit⟩ ← number s (if ok then yes else no)
    return ⟨true,s.set! dst (.word value),m,fun x => by
      simp only [runOp,Env.arg _ h,Env.arg _ g,eq x,Env.arg _ hit,Env.put,Env.value,
        bind,Except.bind,pure,Except.pure]⟩
  | .bin f dst lhs rhs =>
    let ⟨a,h⟩ ← number s lhs
    let ⟨b,g⟩ ← number s rhs
    let ⟨out,eq⟩ ← r.bin f a b
    return ⟨true,s.set! dst (.word out),m,fun x => by
      simp only [runOp,Env.arg _ h,Env.arg _ g,eq x,Env.put,Env.value,bind,Except.bind,pure,Except.pure]⟩
  | .clear i =>
    return ⟨true,s.set! i .vacant,m,fun _ => by simp only [runOp,Env.put,Env.value,pure,Except.pure]⟩
  | .move src dst =>
    let ⟨sym,h,filled⟩ ← occupied? s src
    return ⟨true,(s.set! src .vacant).set! dst sym,m,fun x => by
      obtain ⟨v,eq,got⟩ := live (e x) h filled
      simp only [runOp,got,bind,Except.bind,pure,Except.pure,Env.put,eq]; rfl⟩
  | .drop i =>
    match h : s[i]? with
    | some (.word a) =>
      return ⟨true,s.set! i .vacant,m,fun x => by
        have got : liveAt ((e x).slots s) i = .ok (.word ((e x).number a)) := (e x).live h rfl
        simp only [runOp,Env.put,got,release,Env.value,bind,Except.bind,pure,Except.pure]⟩
    | _ => r.primitive (.drop i) s m
  | op => r.primitive op s m <|> r.scalar? op s m

/-- Stop on a return, a chosen instruction, or a checked source boundary.
    The segment already relates this frame to the starting frame. -/
inductive Boundary (e : World I W V) (p : Checked) (q : CheckedProc) (first : I → Frame) (m : Nat) :
    Type → Type 1 where
  | returns : Boundary e p q first m (Summary e p first m)
  | reaches (pc : Nat) : Boundary e p q first m (Segment e p q first m pc)
  | test (check : ∀ pc s mem cost guarded, Progress e p q first m pc s mem cost guarded → Option α) :
      Boundary e p q first m α

variable {q : CheckedProc} {first : I → Frame} {m : Nat}

@[inline] private def Boundary.hit? (stop : Boundary e p q first m α)
    (path : Progress e p q first m pc s mem cost guarded) : Option α :=
  match stop with
  | .returns =>
    match h : q.code[pc]? with
    | some (.ret _) => some (path.segment.ret h)
    | _ => none
  | .reaches dest => if h : pc = dest then some (h ▸ path.segment) else none
  | .test check => check pc s mem cost guarded path

/-- Carry the current slots separately from the path proof so each update
    can reuse the array. Recursion on the instruction budget is tail recursive. -/
@[nospecialize] def follow (r : Reader e p) (invoke : Summarize e p) (boundary : Boundary e p q first m α) :
    Nat → Bool → ∀ {pc s mem cost guarded}, Progress e p q first m pc s mem cost guarded → Option α
  | 0,_,_,_,_,_,_,_ => none
  | fuel+1,again,pc,s,mem,_,_,path =>
    match (if again then none else boundary.hit? path) with
    | some a => some a
    | none =>
      match h : q.code[pc]? with
      | some (.jump _) => follow r invoke boundary fuel false (path.jump h)
      | some (.step (.call name _ args windows) ..) => do
        match target : findProc p name with
        | .error _ => none
        | .ok callee =>
          if plain : callee.decl.nativeLeaf.isSome = false then
            let b ← r.prepare? s args windows
            let worker ← invoke callee b.passed mem
            if enough : args.length ≤ worker.out.size then
              follow r invoke boundary fuel false (path.call h target plain b worker enough)
            else none
          else none
      | some (.step op ..) => do
        let effect ← effect? r op s mem
        follow r invoke boundary fuel false (path.step h effect)
      | _ => none

private def run? (r : Reader e p) : Nat → Summarize e p
  | 0, _, _, _ => none
  | depth+1, q, s, m => do
    if let some summary := r.worker q s m then return summary
    let start ← Segment.start? e p q s m
    follow r (run? r depth) .returns (q.code.size * (r.trips+1)) false start.path

/-- Inline acyclic adapter calls, stopping at any worker with a proven
    summary. One branch is followed for the entire class of inputs. -/
def summarize? (r : Reader e p) : Summarize e p := run? r p.procs.length

/-- Check the remainder of a procedure from an explicit local frame. -/
def from? (r : Reader e p) (q : CheckedProc) (pc : Nat) (s : Template W V) (m : Nat) :
    Option (Summary e p (site e q pc s) m) :=
  follow r r.summarize? .returns q.code.size false (.here pc s)

/-- With `again`, take at least one instruction before stopping. This
    checks the full path from a loop head back to that same head. -/
@[nospecialize] def segment? (r : Reader e p) (q : CheckedProc) (pc stop : Nat) (s : Template W V)
    (m := 0) (again := false) : Option (Segment e p q (site e q pc s) m stop) :=
  follow r r.summarize? (.reaches stop) (q.code.size+1) again (.here pc s)

@[nospecialize] def prelude? (r : Reader e p) (q : CheckedProc) (stop : Nat) (args : Template W V) (m := 0) :
    Option (Segment e p q (entry e q args) m stop) := do
  let start ← Segment.start? e p q args m
  follow r r.summarize? (.reaches stop) (q.code.size+1) false start.path

end Reader

/-- Compare the observed return with a specification of the public slots.
    Private locals are intentionally outside the caller's contract. -/
structure CheckedReturn (e : World I W V) (p : Checked) (q : CheckedProc)
    (args out : Template W V) (ok guardOnly : Bool) (start final : Nat) where
  cost : Cost
  executes : ∀ x, Returns p (e x).policy (cost.bound (e x).units) (entry e q args x)
    ((e x).memory start) ok ((e x).slots out) ((e x).memory final)
  preflight : guardOnly = true → ∀ x, Preflight (e x).policy (entry e q args x) ((e x).memory start)

@[nospecialize] def Reader.check [DecidableEq W] [DecidableEq V] {e : World I W V} (r : Reader e p)
    (q : CheckedProc) (args out : Template W V) (ok : Bool) (guardOnly := false) (start final := 0) :
    Option (CheckedReturn e p q args out ok guardOnly start final) := do
  guard (args.size == q.decl.args.length)
  let answer ← r.summarize? q args start
  let complete ← answer.finish? ok out final
  if h : guardOnly = true → answer.guardOnly = true then
    return ⟨complete.cost,complete.runs,fun g => answer.preflight (h g)⟩
  none

end Vive.Core.Reference.Library.Adapter
