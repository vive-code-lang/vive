import Std

/-! The scheduler model is a finite table of recursive procedures.
Entries and exits describe local state. A primitive produces a yes/no outcome
or waits. A cut partitions local state, retaining a frame around a call or
giving one part to each forked child. One global store is threaded through
every task instruction. The scheduler chooses which child runs at each fork. -/
namespace Vive.Language

def pick (v : α × α) (b : Bool) : α := if b then v.1 else v.2

inductive Instr (Op Cut : Type) where
  | step (op : Op) (yes no : Nat)
  | jump (target : Nat)
  | branch (yes no : Nat)
  | ret (success : Bool)
  | call (cut : Cut) (callee yes no : Nat)
  | tail (callee : Nat)
  | fork (cut : Cut) (leftProc rightProc yes no : Nat)
  deriving Repr

instance [Inhabited Op] : Inhabited (Instr Op Cut) := ⟨.step default 0 0⟩

def Instr.retarget (target : Nat → Nat) : Instr Op Cut → Instr Op Cut
  | .step op yes no => .step op (target yes) (target no)
  | .jump dst => .jump (target dst)
  | .branch yes no => .branch (target yes) (target no)
  | .call cut id yes no => .call cut id (target yes) (target no)
  | .fork cut l r yes no => .fork cut l r (target yes) (target no)
  | instr => instr

@[match_pattern, inline] abbrev Instr.prim (op : Op) (yes no : Nat) : Instr Op Cut :=
  .step op yes no

structure Proc (T Op Cut : Type) where
  entry : T
  exits : T × T
  blocks : List (T × Instr Op Cut)
  deriving Repr

abbrev Program (T Op Cut : Type) := List (Proc T Op Cut)

structure Rules (T Op Cut : Type) where
  prim : Op → T → Option (Option T × Option T)
  split : Cut → T → Option (T × T)
  join : Cut → T → T → Option T
  fits : T → T → Bool

inductive Effect (X G : Type) where
  | wait
  | next (outcome : Bool) (localState : X) (shared : G)
  deriving Repr

structure Runtime (X Op Cut E G : Type) where
  prim : Op → X → G → E → Option (Effect X G)
  split : Cut → X → Option (X × X)
  join : Cut → X → X → Option X

/-- Territories are proof-only. A partition records which siblings may act
    concurrently and which shared changes their suspended state tolerates. -/
structure Model (D T X Cut G : Type) where
  rep : D → T → X → G → Prop
  world : G → Prop
  family : Cut → D → D → D → Prop
  acts : D → G → G → Prop
  tolerates : D → G → G → Prop

structure Laws (r : Rules T Op Cut) (rt : Runtime X Op Cut E G) (m : Model D T X Cut G) : Prop where
  widen : ∀ {d s t x g}, r.fits s t = true → m.rep d s x g → m.rep d t x g
  refl : ∀ d g, m.acts d g g
  stable : ∀ {d t x g h}, m.tolerates d g h → m.rep d t x g → m.rep d t x h
  descend : ∀ {k d l t g h}, m.family k d l t → m.tolerates d g h →
    m.tolerates l g h ∧ m.tolerates t g h
  left : ∀ {k d l t g h}, m.family k d l t → m.acts l g h →
    m.acts d g h ∧ m.tolerates t g h
  right : ∀ {k d l t g h}, m.family k d l t → m.acts t g h →
    m.acts d g h ∧ m.tolerates l g h
  primitive : ∀ {op t outs d x g e}, r.prim op t = some outs → m.rep d t x g → m.world g →
    rt.prim op x g e = some .wait ∨ ∃ b y h u, rt.prim op x g e = some (.next b y h) ∧
      pick outs b = some u ∧ m.rep d u y h ∧ m.world h ∧ m.acts d g h
  partition : ∀ {k d t l v x g}, r.split k t = some (l, v) → m.rep d t x g → m.world g →
    ∃ y z a b, rt.split k x = some (y,z) ∧ m.family k d a b ∧ m.rep a l y g ∧ m.rep b v z g
  recombine : ∀ {k d a b l v t x y g}, r.join k l v = some t → m.family k d a b →
    m.rep a l x g → m.rep b v y g → m.world g →
    ∃ z, rt.join k x y = some z ∧ m.rep d t z g

def both (test : Bool → Bool) := test true && test false

def edge (r : Rules T Op Cut) (f : Proc T Op Cut) (t : T) (label : Nat) : Bool :=
  f.blocks[label]?.any fun b => r.fits t b.1

def checkBlock (r : Rules T Op Cut) (p : Program T Op Cut) (f : Proc T Op Cut)
    (t : T) : Instr Op Cut → Bool
  | .prim op yes no => (r.prim op t).any fun outs => both fun b =>
      (pick outs b).all fun u => edge r f u (pick (yes,no) b)
  | .jump to => edge r f t to
  | .branch yes no => both fun b => edge r f t (pick (yes,no) b)
  | .ret b => r.fits t (pick f.exits b)
  | .tail callee => p[callee]?.any fun cal => r.fits t cal.entry &&
      both fun b => r.fits (pick cal.exits b) (pick f.exits b)
  | .call cut callee yes no => (r.split cut t).any fun parts => p[callee]?.any fun cal =>
      r.fits parts.1 cal.entry && both fun b =>
        (r.join cut (pick cal.exits b) parts.2).any fun u => edge r f u (pick (yes,no) b)
  | .fork cut l r' yes no => (r.split cut t).any fun parts =>
      p[l]?.any fun lf => p[r']?.any fun rf =>
        r.fits parts.1 lf.entry && r.fits parts.2 rf.entry && both fun bl => both fun br =>
          (r.join cut (pick lf.exits bl) (pick rf.exits br)).any fun u =>
            edge r f u (pick (yes,no) (bl && br))

def check (r : Rules T Op Cut) (p : Program T Op Cut) : Bool := p.all fun f =>
  edge r f f.entry 0 && f.blocks.all (fun (t,i) => checkBlock r p f t i)

abbrev Image (Op Cut : Type) := List (List (Instr Op Cut))

def erase (p : Program T Op Cut) : Image Op Cut := p.map fun f => f.blocks.map Prod.snd

inductive Machine (X Cut : Type) where
  | active (proc pc : Nat) (x : X)
  | returned (success : Bool) (x : X)
  | calling (proc yes no : Nat) (cut : Cut) (frame : X) (child : Machine X Cut)
  | joining (proc yes no : Nat) (cut : Cut) (left right : Machine X Cut)
  deriving Repr

def Machine.result? : Machine X Cut → Option (Bool × X)
  | .returned b x => some (b,x)
  | _ => none

def Machine.results (l r : Machine X Cut) : Option ((Bool × X) × (Bool × X)) := do
  return (← l.result?, ← r.result?)

structure Turn (E : Type) where
  path : List Bool := []
  branch : Bool := true
  env : E
  deriving Repr

def fetch (p : Image Op Cut) (f pc : Nat) : Option (Instr Op Cut) := p[f]?.bind (·[pc]?)

def dispatch (rt : Runtime X Op Cut E G) (e : Turn E) (f pc : Nat) (x : X) (g : G) :
    Instr Op Cut → Option (Machine X Cut × G)
  | .prim op yes no => do
      match ← rt.prim op x g e.env with
      | .wait => return (.active f pc x, g)
      | .next b y h => return (.active f (pick (yes,no) b) y, h)
  | .jump to => some (.active f to x,g)
  | .branch yes no => some (.active f (pick (yes,no) e.branch) x,g)
  | .ret b => some (.returned b x,g)
  | .tail callee => some (.active callee 0 x,g)
  | .call k callee yes no => do
      let (arg, frame) ← rt.split k x
      return (.calling f yes no k frame (.active callee 0 arg), g)
  | .fork k l r yes no => do
      let (x,y) ← rt.split k x
      return (.joining f yes no k (.active l 0 x) (.active r 0 y),g)

def step (rt : Runtime X Op Cut E G) (p : Image Op Cut) (turn : Turn E) :
    Machine X Cut → G → Option (Machine X Cut × G)
  | .active f pc x, g => do dispatch rt turn f pc x g (← fetch p f pc)
  | .returned b x, g => some (.returned b x, g)
  | .calling f yes no cut frame child, g => do
    match child.result? with
    | some (b,x) => return (.active f (pick (yes,no) b) (← rt.join cut x frame), g)
    | _ =>
      let (c,h) ← step rt p turn child g
      return (.calling f yes no cut frame c,h)
  | .joining f yes no cut l r, g => do
    match l.results r with
    | some ((bl,x),(br,y)) =>
      return (.active f (pick (yes,no) (bl && br)) (← rt.join cut x y), g)
    | none =>
      let next := {turn with path := turn.path.tail}
      if turn.path.head? == some false then
        let (r',h) ← step rt p next r g
        return (.joining f yes no cut l r',h)
      else
        let (l',h) ← step rt p next l g
        return (.joining f yes no cut l' r,h)

def run (rt : Runtime X Op Cut E G) (p : Image Op Cut) (s : Machine X Cut) (g : G) :
    List (Turn E) → Option (Machine X Cut × G)
  | [] => some (s,g)
  | e :: es => do
    let (t,h) ← step rt p e s g
    run rt p t h es

private theorem some_of_any {x : Option A} {f : A → Bool} (ok : x.any f = true) :
    ∃ a, x = some a ∧ f a = true := by cases x <;> simp_all

private theorem both_at {f : Bool → Bool} (ok : both f = true) (b : Bool) : f b = true := by
  cases b <;> first | exact (Bool.and_eq_true_iff.mp ok).2 | exact (Bool.and_eq_true_iff.mp ok).1

private theorem proc_ok {p : Program T Op Cut} {f : Nat} (ok : check r p = true) (found : p[f]? = some dec) :
    edge r dec dec.entry 0 = true ∧
    ∀ {pc : Nat} {t i}, dec.blocks[pc]? = some (t,i) → checkBlock r p dec t i = true := by
  obtain ⟨atEntry, blocks⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok dec (List.mem_of_getElem? found))
  exact ⟨atEntry, fun h => List.all_eq_true.mp blocks _ (List.mem_of_getElem? h)⟩

private theorem fetch_ok {p : Program T Op Cut} (found : p[f]? = some dec)
    (block : dec.blocks[pc]? = some (t,i)) : fetch (erase p) f pc = some i := by
  simp [fetch, erase, List.getElem?_map, found, block]

private def Resume (r : Rules T Op Cut) (f : Proc T Op Cut) (k : Cut)
    (outs : T × T) (frame : T) (yes no : Nat) : Prop :=
  ∀ b, ∃ u, r.join k (pick outs b) frame = some u ∧ edge r f u (pick (yes,no) b) = true

private def Merge (r : Rules T Op Cut) (f : Proc T Op Cut) (k : Cut)
    (ls rs : T × T) (yes no : Nat) : Prop :=
  ∀ bl br, ∃ u, r.join k (pick ls bl) (pick rs br) = some u ∧
    edge r f u (pick (yes,no) (bl && br)) = true

/-- A certificate for the current raw control tree. Saved call frames retain
    their territory while the callee runs. A fork retains both territories,
    irrespective of how often each sibling is scheduled. -/
inductive Typed (r : Rules T Op Cut) (m : Model D T X Cut G) (p : Program T Op Cut) :
    D → G → (T × T) → Machine X Cut → Prop where
  | active : p[f]? = some dec → dec.blocks[pc]? = some (t,i) → m.rep d t x g →
    Typed r m p d g dec.exits (.active f pc x)
  | returned : m.rep d (pick outs b) x g → Typed r m p d g outs (.returned b x)
  | weaken : Typed r m p d g inner s → (∀ b, r.fits (pick inner b) (pick outs b) = true) →
    Typed r m p d g outs s
  | calling : p[f]? = some dec → m.family k d child frame → m.rep frame ft y g →
    Typed r m p child g outs c → Resume r dec k outs ft yes no →
    Typed r m p d g dec.exits (.calling f yes no k y c)
  | joining : p[f]? = some dec → m.family k d left right →
    Typed r m p left g ls l → Typed r m p right g rs t → Merge r dec k ls rs yes no →
    Typed r m p d g dec.exits (.joining f yes no k l t)

private theorem at_edge (law : Laws r rt m) (fnd : p[f]? = some dec)
    (ok : edge r dec t label = true) (here : m.rep d t x g) :
    Typed r m p d g dec.exits (.active f label x) := by
  obtain ⟨⟨ty,i⟩, block, fit⟩ := some_of_any ok
  exact .active fnd block (law.widen fit here)

private theorem enter (law : Laws r rt m) (verified : check r p = true)
    (fnd : p[f]? = some dec) (here : m.rep d dec.entry x g) :
    Typed r m p d g dec.exits (.active f 0 x) :=
  at_edge law fnd (proc_ok verified fnd).1 here

theorem Typed.result (law : Laws r rt m) (typed : Typed r m p d g outs s)
    (stop : s.result? = some (b,x)) : m.rep d (pick outs b) x g := by
  induction typed with
  | active | calling | joining => contradiction
  | returned h => cases stop; exact h
  | weaken _ bound ih => exact law.widen (bound b) (ih stop)

private theorem Typed.stable (law : Laws r rt m) (typed : Typed r m p d g outs s)
    (env : m.tolerates d g h) : Typed r m p d h outs s := by
  induction typed with
  | active f b rep => exact .active f b (law.stable env rep)
  | returned rep => exact .returned (law.stable env rep)
  | weaken _ bound ih => exact .weaken (ih env) bound
  | calling f partition frame _ resume ih =>
    obtain ⟨l,r'⟩ := law.descend partition env
    exact .calling f partition (law.stable r' frame) (ih l) resume
  | joining f partition _ _ merge l r' =>
    obtain ⟨le,ri⟩ := law.descend partition env
    exact .joining f partition (l le) (r' ri) merge

private def SafeStep (r : Rules T Op Cut) (rt : Runtime X Op Cut E G) (m : Model D T X Cut G)
    (p : Program T Op Cut) (d : D) (g : G) (outs : T × T) (turn : Turn E) (s : Machine X Cut) : Prop :=
  ∃ t h, step rt (erase p) turn s g = some (t,h) ∧ Typed r m p d h outs t ∧
    m.acts d g h ∧ m.world h

variable {r : Rules T Op Cut} {rt : Runtime X Op Cut E G} {m : Model D T X Cut G} {p : Program T Op Cut}

private theorem active_safe (law : Laws r rt m) (checked : check r p = true)
    (found : p[f]? = some dec) (block : dec.blocks[pc]? = some (t,i)) (rep : m.rep d t x g)
    (world : m.world g) (e : Turn E) : SafeStep r rt m p d g dec.exits e (.active f pc x) := by
  have ci := (proc_ok checked found).2 block
  have fetch := fetch_ok found block
  unfold SafeStep
  simp only [step, fetch, Option.bind_some]
  cases i with
  | step op yes no =>
    obtain ⟨outs, rule, edges⟩ := some_of_any ci
    rcases law.primitive (e := e.env) rule rep world with wait | ⟨b,y,h,u,actual, chosen, ty, hg, change⟩
    · exact ⟨_, _, by simp [dispatch, wait], .active found block rep, law.refl d g, world⟩
    · have edge' : edge r dec u (pick (yes,no) b) = true := by simpa [chosen] using both_at edges b
      exact ⟨_, _, by simp [dispatch, actual], at_edge law found edge' ty, change, hg⟩
  | jump target =>
    exact ⟨_,_,rfl,at_edge law found ci rep, law.refl d g, world⟩
  | branch yes no =>
    have edges : both (fun b => edge r dec t (pick (yes,no) b)) = true := ci
    exact ⟨_,_,rfl,at_edge law found (both_at edges e.branch) rep, law.refl d g, world⟩
  | ret b => exact ⟨_,_,rfl,.returned (law.widen ci rep), law.refl d g, world⟩
  | tail callee =>
    obtain ⟨cal, fnd, good⟩ := some_of_any ci
    obtain ⟨entry, exits⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨_,_,rfl,.weaken (enter law checked fnd (law.widen entry rep)) (both_at exits), law.refl d g, world⟩
  | call k callee yes no =>
    obtain ⟨⟨arg,frame⟩, cut, sel⟩ := some_of_any ci
    obtain ⟨cal, fnd, good⟩ := some_of_any sel
    obtain ⟨fit, resumes⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨y,z,a,b,partition,family,argOK,frameOK⟩ := law.partition cut rep world
    exact ⟨_,_,by simp [dispatch, partition], .calling found family frameOK
      (enter law checked fnd (law.widen fit argOK)) (fun v => some_of_any (both_at resumes v)),
      law.refl d g, world⟩
  | fork k l r' yes no =>
    obtain ⟨⟨left,right⟩, cut, sel⟩ := some_of_any ci
    obtain ⟨lf, fl, rest⟩ := some_of_any sel
    obtain ⟨rf, fr, good⟩ := some_of_any rest
    obtain ⟨fit, merges⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp fit
    obtain ⟨y,z,a,b,partition,family,lt,rt'⟩ := law.partition cut rep world
    exact ⟨_,_,by simp [dispatch, partition], .joining found family
      (enter law checked fl (law.widen hl lt)) (enter law checked fr (law.widen hr rt'))
      (fun bl br => some_of_any (both_at (both_at merges bl) br)), law.refl d g, world⟩

private theorem results_some {l r : Machine X Cut}
    (ready : l.results r = some (x,y)) : l.result? = some x ∧ r.result? = some y := by
  cases hl : l.result? <;> cases hr : r.result? <;> simp_all [Machine.results]

private theorem step_safe (law : Laws r rt m) (verified : check r p = true)
    (typed : Typed r m p d g outs s) (world : m.world g) (e : Turn E) :
    SafeStep r rt m p d g outs e s := by
  induction typed generalizing e with
  | active found block rep => exact active_safe law verified found block rep world e
  | returned rep => exact ⟨_,_,rfl,.returned rep,law.refl _ _,world⟩
  | weaken _ bound ih =>
    obtain ⟨t,h,one,ty,changed,good⟩ := ih world e
    exact ⟨t,h,one,.weaken ty bound,changed,good⟩
  | @calling f dec k d a b ft y g out c yes no found family frame child resume ih =>
    cases done : c.result? with
    | some pair =>
      obtain ⟨flag,x⟩ := pair
      obtain ⟨u, join, successor⟩ := resume flag
      obtain ⟨z,raw,rests⟩ := law.recombine join family (child.result law done) frame world
      exact ⟨_,_,by simp [step,done,raw],at_edge law found successor rests,law.refl d g,world⟩
    | none =>
      obtain ⟨c',h,one,child',changed,good⟩ := ih world e
      obtain ⟨lift,framed⟩ := law.left family changed
      exact ⟨_,_,by simp [step,done,one],.calling found family (law.stable framed frame) child' resume,
        lift,good⟩
  | @joining f dec k d a b g ls l rs right yes no found family left rightTy merge il ir =>
    cases ready : l.results right with
    | some pair =>
      obtain ⟨⟨bl,x⟩,⟨br,y⟩⟩ := pair
      obtain ⟨lh,rh⟩ := results_some ready
      obtain ⟨u,join,successor⟩ := merge bl br
      obtain ⟨z,raw,rep⟩ := law.recombine join family (left.result law lh) (rightTy.result law rh) world
      exact ⟨_,_,by simp [step,ready,raw],at_edge law found successor rep,law.refl d g,world⟩
    | none =>
      let next := {e with path := e.path.tail}
      by_cases goRight : e.path.head? == some false
      · obtain ⟨t,h,one,rt',changed,good⟩ := ir world next
        obtain ⟨lift,framed⟩ := law.right family changed
        dsimp [next] at one
        exact ⟨_,_,by simp [step,ready,goRight,one],
          .joining found family (left.stable law framed) rt' merge,lift,good⟩
      · obtain ⟨t,h,one,lt',changed,good⟩ := il world next
        obtain ⟨lift,framed⟩ := law.left family changed
        dsimp [next] at one
        exact ⟨_,_,by simp [step,ready,goRight,one],
          .joining found family lt' (rightTy.stable law framed) merge,lift,good⟩

/-- Shared-state changes made by any scheduled subtree satisfy that subtree’s
    territory guarantee, including across nested calls and forks. -/
theorem step_acts (law : Laws r rt m) (verified : check r p = true)
    (typed : Typed r m p d g outs s) (world : m.world g)
    (ran : step rt (erase p) e s g = some (t,h)) : m.acts d g h := by
  obtain ⟨u,j,one,_,changed,_⟩ := step_safe law verified typed world e
  rw [ran] at one
  cases one
  exact changed

/-- Every finite interleaving of a checked control tree executes without a raw
    fault. Frames, pending joins, callee signatures, and the shared invariant
    persist at every prefix. Waiting or divergence has no completion promise. -/
theorem prefixes (law : Laws r rt m) (verified : check r p = true)
    (typed : Typed r m p d g outs s) (world : m.world g) (es : List (Turn E)) :
    ∃ t h, run rt (erase p) s g es = some (t,h) ∧ Typed r m p d h outs t ∧ m.world h := by
  induction es generalizing s g with
  | nil => exact ⟨s,g,rfl,typed,world⟩
  | cons e es ih =>
    obtain ⟨t,h,step,ty,_,good⟩ := step_safe law verified typed world e
    obtain ⟨u,j,more,final⟩ := ih ty good
    exact ⟨u,j,by simp [run,step,more],final⟩

/-- Whole-program entry requires the declared input, library laws, and an
    initially valid shared store. The schedule, recursion depth, and outcome
    oracle are universally quantified. A returned value meets the declaration. -/
theorem checked_run (law : Laws r rt m) (verified : check r p = true)
    (found : p[f]? = some proc) (entry : m.rep d proc.entry x g) (world : m.world g)
    (schedule : List (Turn E)) :
    ∃ t h, run rt (erase p) (.active f 0 x) g schedule = some (t,h) ∧
      Typed r m p d h proc.exits t ∧ m.world h ∧
      ∀ b y, t.result? = some (b,y) → m.rep d (pick proc.exits b) y h := by
  obtain ⟨t,h,ran,valid,good⟩ := prefixes law verified (enter law verified found entry) world schedule
  exact ⟨t,h,ran,valid,good,fun _ _ stop => valid.result law stop⟩

end Vive.Language
