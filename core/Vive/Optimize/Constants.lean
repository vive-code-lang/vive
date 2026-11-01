import Vive.Std.Model
import Vive.Optimize.Flow

/-! Conditional constant propagation on an already admitted procedure.
An absent block state means that no executable edge reached the block. An
absent slot value means that its word is unknown. Meeting two executable
edges retains only the word constants on which both edges agree. -/
namespace Vive.Optimize.Constants

open Language System

abbrev Statement := Instr Standard.Op Standard.Cut
abbrev Facts := Array (Option Word)

private def meet (a b : Facts) : Facts :=
  a.zipWith (fun x y => if x == y then x else none) b

private def substArg (facts : Facts) : Arg → Arg
  | .reg i => (facts[i]?.join).elim (.reg i) .lit
  | a => a

private def known : Arg → Option Word
  | .lit n => some n
  | .reg _ => none

private def mapArgs (g : Arg → Arg) : Op → Op
  | .set dst a => .set dst (g a)
  | .ctz dst a => .ctz dst (g a)
  | .bin f dst a b => .bin f dst (g a) (g b)
  | .test f a b => .test f (g a) (g b)
  | .allocate dst n => .allocate dst (g n)
  | .grow slot n => .grow slot (g n)
  | .load dst src i => .load dst src (g i)
  | .store dst i v => .store dst (g i) (g v)
  | .copy dst d src s n => .copy dst (g d) src (g s) (g n)
  | .save slot a => .save slot (g a)
  | op => op

private def foldBin (f : Bin) : Arg → Arg → Option Arg
  | .lit a, .lit b => some (.lit (f.eval a b))
  | .reg i, .reg j =>
    if i != j then none else match f with
    | .sub | .xor => some (.lit 0)
    | .band | .bor => some (.reg i)
    | _ => none
  | .reg i, .lit n => match f with
    | .add | .sub | .xor | .bor => if n == 0 then some (.reg i) else none
    | .mul => if n == 0 then some (.lit 0) else if n == 1 then some (.reg i) else none
    | .band => if n == 0 then some (.lit 0) else none
    | .shl | .shr => if n % 64 == 0 then some (.reg i) else none
    | .mulHi | .order | .ashr _ => none
  | .lit n, .reg i => match f with
    | .add | .xor | .bor => if n == 0 then some (.reg i) else none
    | .mul => if n == 0 then some (.lit 0) else if n == 1 then some (.reg i) else none
    | .band => if n == 0 then some (.lit 0) else none
    | _ => none

private def foldCmp (c : Cmp) : Arg → Arg → Option Bool
  | .lit x, .lit y => some (c.eval x y)
  | .reg i, .reg j => if i == j then some (c.eval 0 0) else none
  | .reg _, .lit n => match c with
    | .lt => if n == 0 then some false else none
    | _ => none
  | .lit n, .reg _ => match c with
    | .le => if n == 0 then some true else none
    | _ => none

private def foldOp (op : Op) (yes no : Nat) : Statement :=
  let prim op := Instr.prim (.inl (.system op) : Standard.Op) yes no
  match op with
  | .bin f dst a b =>
    (foldBin f a b).elim (prim (.bin f dst a b)) fun v => prim (.set dst v)
  | .ctz dst (.lit n) => prim (.set dst (.lit (trailingZeros n)))
  | .test c a b =>
    (foldCmp c a b).elim (prim (.test c a b)) fun result => .jump (pick (yes,no) result)
  | op => prim op

/-- Only a pure comparison may become a jump. Every memory, resource and
library operation still executes on its original success and failure edges. -/
def rewrite (facts : Facts) : Statement → Statement
  | .prim (.inl (.system op)) yes no => foldOp (mapArgs (substArg facts) op) yes no
  | stmt => stmt

/-- A successful equality test fixes an unknown register when its other
operand is literal. This is useful for dispatch on integer tags. -/
private def onEqual (s : Facts) : Arg → Arg → Facts
  | .reg i, .lit n | .lit n, .reg i => s.setIfInBounds i (some n)
  | _, _ => s

private def sysEdges (s : Facts) (yes no : Nat) : Op → List (Nat × Facts)
  | .set d a => [(yes, s.setIfInBounds d (known a))]
  | .bin _ d .. | .ctz d _ => [(yes, s.setIfInBounds d none)]
  | .move src dst => [(yes, (s.setIfInBounds src none).setIfInBounds dst s[src]?.join)]
  | .clear i | .release i => [(yes, s.setIfInBounds i none)]
  | .cleanup => [(yes, Array.replicate s.size none)]
  | .allocate d _ | .load d .. | .restore d _ => [(yes, s.setIfInBounds d none), (no, s)]
  | .test .eq a b => [(yes, onEqual s a b), (no, s)]
  | .save .. => [(yes, s)]
  | .test .. | .grow .. | .store .. | .copy .. | .views .. => [(yes,s), (no,s)]

private def edges (s : Facts) : Statement → List (Nat × Facts)
  | .prim (.inl (.system op)) yes no => sysEdges s yes no op
  | .prim (.inl (.recvWord _ d)) yes no => [(yes, s.setIfInBounds d none), (no,s)]
  | .prim _ yes no | .branch yes no => [(yes,s), (no,s)]
  | .jump target => [(target,s)]
  | .call cut _ yes no =>
    let out := s.mapIdx fun i v => if i < cut.1.1 then none else v
    [(yes,out), (no,out)]
  | .fork _ _ _ yes no =>
    let out := Array.replicate s.size none
    [(yes,out), (no,out)]
  | .tail _ | .ret _ => []

def statements (p : Proc Standard.Ctx Standard.Op Standard.Cut) : Array Statement :=
  p.blocks.toArray.map Prod.snd

private def transfer (code : Array Statement) (pc : Nat) (s : Facts) : List (Nat × Facts) :=
  code[pc]?.elim [] fun stmt => edges s (rewrite s stmt)

/-- PC indices never change. Native code can omit absent PCs. The checked
graph remains the reference image, including on analysis budget exhaustion. -/
def optimize (proc : Proc Standard.Ctx Standard.Op Standard.Cut) : Array (Option Statement) :=
  let code := statements proc
  let inputs := Array.replicate proc.entry.1.1.length none
  match forward code.size inputs meet (transfer code) with
  | none => code.map some
  | some reached => code.zipWith (fun stmt s => s.map (rewrite · stmt)) reached

def Holds (s : Facts) (x : State) : Prop :=
  ∀ i v, s[i]?.join = some v → getWord? x i = some v

private theorem entryHolds (n : Nat) : Holds (Array.replicate n none) x := by
  intro i v word
  simp only [Array.getElem?_replicate] at word
  split at word <;> contradiction

private theorem meetHolds (incoming : Holds b x) : Holds (meet a b) x := by
  intro i v value
  obtain ⟨u,w,_,atW,both⟩ := Array.getElem?_zipWith_eq_some.mp (Option.join_eq_some.mp value)
  split at both
  · rename_i same
    exact incoming i v (Option.join_eq_some.mpr (by rwa [← beq_iff_eq.mp same, both] at atW))
  · contradiction

/-- A callee may overwrite every word in its prefix. The saved suffix retains
its indices when the callee returns. -/
private theorem frameHolds (accurate : Holds s x) (same : ∀ i, cut ≤ i → y[i]? = x[i]?) :
    Holds (s.mapIdx (fun i v => if i < cut then none else v)) y := by
  intro i v word
  have hit := Option.join_eq_some.mp word
  rw [Array.getElem?_mapIdx] at hit
  by_cases callee : i < cut
  · simp [callee] at hit
  · have keep : s[i]?.join = some v := Option.join_eq_some.mpr (by simpa [callee] using hit)
    rw [getWord?, same i (Nat.le_of_not_gt callee)]
    exact accurate i v keep

private theorem substArg_sound (h : Holds s x) (a : Arg) : (substArg s a).eval x = a.eval x := by
  cases a with
  | lit => rfl
  | reg i =>
    cases found : s[i]?.join with
    | none => simp only [substArg, found, Option.elim]
    | some v => simp only [substArg, found, Option.elim, IR.Arg.eval, h i v found]

private theorem mapArgs_sound (h : Holds s x) (op : Op) :
    exec (mapArgs (substArg s) op) x env = exec op x env := by
  cases op <;> simp only [mapArgs, exec, substArg_sound h]

private theorem foldBin_sound {f : Bin} {a b out : Arg}
    (ha : a.eval x = some av) (hb : b.eval x = some bv) (folded : foldBin f a b = some out) :
    out.eval x = some (f.eval av bv) := by
  cases a <;> cases b <;> cases f <;>
    simp only [foldBin, IR.Arg.eval, Option.some.injEq] at folded ha hb <;>
    (repeat' split at folded) <;> simp_all [IR.Arg.eval, IR.Bin.eval] <;> subst out <;> simp_all [IR.Arg.eval]

private theorem foldCmp_sound {c : Cmp} {a b : Arg} {out : Bool}
    (ha : a.eval x = some av) (hb : b.eval x = some bv) (folded : foldCmp c a b = some out) :
    c.eval av bv = out := by
  cases a <;> cases b <;> cases c <;>
    simp only [foldCmp, IR.Arg.eval, Option.some.injEq] at folded ha hb <;>
    (repeat' split at folded) <;> simp_all [IR.Cmp.eval, UInt64.lt_irrefl, UInt64.le_refl]

private theorem dispatchSys_eq {x : Standard.Local} {g : Standard.Shared bits} {turn : Turn Standard.Event} :
    dispatch (Standard.runtime cap tk) turn f pc x g (.prim (.inl (.system op)) yes no) =
      (exec op x.1.1 turn.env.1.1).map (fun (b,y) =>
        (.active f (pick (yes,no) b) ((y,x.1.2),x.2),g)) := by
  obtain ⟨⟨heap,ch⟩,libs⟩ := x
  obtain ⟨⟨⟨⟩,queue⟩,world⟩ := g
  obtain ⟨path,branch,⟨⟨choice,io⟩,event⟩⟩ := turn
  cases ran : exec op heap choice with
  | none => simp [dispatch, Standard.runtime, Link.left_effect, LinkProgram.runtime, System.runtime, ran]
  | some p => cases p; simp [dispatch, Standard.runtime, Link.left_effect, LinkProgram.runtime, System.runtime, ran]

private theorem dispatchSys {x : Standard.Local} {g : Standard.Shared bits} {turn : Turn Standard.Event}
    {op : Op} (h : exec op x.1.1 turn.env.1.1 = some (b,y)) :
    dispatch (Standard.runtime cap tk) turn f pc x g (.prim (.inl (.system op)) yes no) =
      some (.active f (pick (yes,no) b) ((y,x.1.2),x.2),g) := by rw [dispatchSys_eq, h]; rfl

private theorem foldOp_sound (ran : exec op x env = some (b,y)) :
    (∃ op', foldOp op yes no = .prim (.inl (.system op')) yes no ∧ exec op' x env = some (b,y)) ∨
      (foldOp op yes no = .jump (pick (yes,no) b) ∧ y = x) := by
  cases op <;> try exact .inl ⟨_,rfl,ran⟩
  case ctz dst a => cases a <;> exact .inl ⟨_,rfl,ran⟩
  case bin fn dst a z =>
    cases folded : foldBin fn a z with
    | none => exact .inl ⟨.bin fn dst a z, by simp only [foldOp,folded,Option.elim], ran⟩
    | some v =>
      refine .inl ⟨.set dst v, by simp only [foldOp,folded,Option.elim], ?_⟩
      cases row : x[dst]? <;> cases ha : a.eval x <;> cases hz : z.eval x <;>
        simp [exec, row, ha, hz] at ran
      simpa [exec, row, foldBin_sound ha hz folded] using ran
  case test c a z =>
    cases folded : foldCmp c a z with
    | none => exact .inl ⟨.test c a z, by simp only [foldOp,folded,Option.elim], ran⟩
    | some result =>
      cases ha : a.eval x <;> cases hz : z.eval x <;> simp [exec, ha, hz] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact .inr ⟨by simp only [foldOp, folded, Option.elim, foldCmp_sound ha hz folded], rfl⟩

/-- On every executable System instruction, rewriting a block with accurate
input facts produces the same PC, complete local and shared states in one
standard-machine turn. Admission supplies execution for each System op. -/
theorem rewrite_sound {s : Facts} {x : Standard.Local} {g : Standard.Shared bits}
    {turn : Turn Standard.Event} (accurate : Holds s x.1.1)
    (ran : exec op x.1.1 turn.env.1.1 = some (b,y)) :
    dispatch (Standard.runtime cap tk) turn f pc x g (rewrite s (.prim (.inl (.system op)) yes no)) =
      dispatch (Standard.runtime cap tk) turn f pc x g (.prim (.inl (.system op)) yes no) := by
  rw [dispatchSys ran, rewrite]
  rcases foldOp_sound (yes := yes) (no := no) ((mapArgs_sound accurate op).trans ran) with
    ⟨_,same,exec'⟩ | ⟨same,rfl⟩
  · rw [same, dispatchSys exec']
  · rw [same]; rfl

private theorem writeFact (h : Holds s x) (other : ∀ j, d ≠ j → y[j]? = x[j]?)
    (here : ∀ v, a = some v → getWord? y d = some v) : Holds (s.setIfInBounds d a) y := by
  intro i v fact
  rw [Array.getElem?_setIfInBounds] at fact
  by_cases same : d = i
  · subst i
    rw [if_pos rfl] at fact
    split at fact
    · exact here v fact
    · cases fact
  · rw [if_neg same] at fact
    simpa only [getWord?, other i same] using h i v fact

private theorem forgetRow (h : Holds s x) (r : Row) : Holds (s.setIfInBounds d none) (x.set d r) :=
  writeFact h (fun _ ne => List.getElem?_set_ne ne) (by simp)

private theorem forgetWord (h : Holds s x) (v : Word) : Holds (s.setIfInBounds d none) (putWord x d v) :=
  writeFact h (fun _ ne => List.getElem?_modify_ne _ _ ne) (by simp)

private theorem keepRow (h : Holds s x) (hit : x[d]? = some r)
    (keep : ∀ v, r.val = .word v → out.val = .word v) : Holds s (x.set d out) := by
  intro i v fact
  have actual := h i v fact
  by_cases same : d = i
  · subst i
    rw [getWord?, hit] at actual
    cases hv : r.val <;> simp [hv] at actual
    subst v
    simp [getWord?, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).1, keep _ hv]
  · simpa only [getWord?, List.getElem?_set_ne same] using actual

private theorem keepOwner (h : Holds s x) (hit : x[d]? = some r) (own : r.val.kind = .owner) (out : Row) :
    Holds s (x.set d out) := keepRow h hit (fun v word => by simp [word, Val.kind] at own)

private theorem eqFacts (h : Holds s x) (ha : a.eval x = some v) (hb : b.eval x = some v) :
    Holds (onEqual s a b) x := by
  cases a <;> cases b <;> try exact h
  all_goals
    apply writeFact h (fun _ _ => rfl)
    intro w fact
    simp_all [IR.Arg.eval]

private theorem sysEdges_sound (accurate : Holds s x) (ran : exec op x env = some (b,y)) :
    ∃ out, (pick (yes,no) b,out) ∈ sysEdges s yes no op ∧ Holds out y := by
  cases op <;> simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
    Option.some.injEq, Prod.mk.injEq] at ran
  case set d arg =>
    obtain ⟨row, hr, v, hv, rfl, rfl⟩ := ran
    refine ⟨_, .head _, writeFact accurate (fun _ ne => List.getElem?_modify_ne _ _ ne) ?_⟩
    intro w knownWord
    cases arg with
    | reg => cases knownWord
    | lit n =>
      cases knownWord
      cases hv
      simp [getWord?, putWord, hr]
  case ctz => obtain ⟨_,_,_,_,rfl,rfl⟩ := ran; exact ⟨_, .head _, forgetWord accurate _⟩
  case bin => obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := ran; exact ⟨_, .head _, forgetWord accurate _⟩
  case test c a u =>
    obtain ⟨v, hv, w, hw, rfl, rfl⟩ := ran
    cases c with
    | eq =>
      by_cases same : v = w
      · subst w
        exact ⟨_, by simp [IR.Cmp.eval, pick, sysEdges], eqFacts accurate hv hw⟩
      · exact ⟨s, by simp [IR.Cmp.eval, pick, sysEdges, same], accurate⟩
    | lt | le => cases cmp : IR.Cmp.eval _ v w <;> exact ⟨s, by simp_all [pick, sysEdges], accurate⟩
  case allocate =>
    obtain ⟨_,_,_,_,step⟩ := ran
    split at step
    · obtain ⟨_,_,rfl,rfl⟩ := step; exact ⟨_, .head _, forgetRow accurate _⟩
    · obtain ⟨rfl,rfl⟩ := step; exact ⟨_, .tail _ (.head _), accurate⟩
  case grow d ar =>
    obtain ⟨_,_,r,hr,step⟩ := ran
    split at step
    · contradiction
    · rename_i owner
      have own : r.val.kind = .owner := by simpa using owner
      split at step
      · obtain ⟨out,_,raw⟩ := Option.bind_eq_some.mp step
        cases Option.some.inj raw
        exact ⟨_, .head _, keepOwner accurate hr own _⟩
      · obtain ⟨rfl,rfl⟩ := step; exact ⟨_, .tail _ (.head _), accurate⟩
  case load =>
    obtain ⟨_,_,_,_,step⟩ := ran
    split at step
    · contradiction
    · split at step <;> obtain ⟨rfl,rfl⟩ := step
      · exact ⟨_, .head _, forgetWord accurate _⟩
      · exact ⟨_, .tail _ (.head _), accurate⟩
  case store =>
    obtain ⟨_,_,_,_,r,hr,step⟩ := ran
    split at step
    · contradiction
    · rename_i owner
      have own : r.val.kind = .owner := by simpa using owner
      split at step <;> obtain ⟨rfl,rfl⟩ := step
      · exact ⟨_, .head _, keepOwner accurate hr own _⟩
      · exact ⟨_, .tail _ (.head _), accurate⟩
  case copy =>
    obtain ⟨r,hr,_,_,_,_,_,_,_,_,step⟩ := ran
    split at step
    · contradiction
    · rename_i owners
      have own : r.val.kind = .owner := (by simpa using owners : r.val.kind = .owner ∧ _) |>.1
      split at step <;> obtain ⟨rfl,rfl⟩ := step
      · exact ⟨_, .head _, keepOwner accurate hr own _⟩
      · exact ⟨_, .tail _ (.head _), accurate⟩
  case move src dst =>
    obtain ⟨srcRow,hf,dstRow,ht,rfl,rfl⟩ := ran
    refine ⟨_, .head _, writeFact (forgetRow accurate _) (fun _ ne => List.getElem?_set_ne ne) ?_⟩
    intro v fact
    have word := accurate src v fact
    have bound : dst < (x.set src {dstRow with val := .vacant}).length := by
      simpa using (List.getElem?_eq_some_iff.mp ht).1
    simpa only [getWord?, hf, List.getElem?_set_self bound] using word
  case clear => obtain ⟨_,_,rfl,rfl⟩ := ran; exact ⟨_, .head _, forgetRow accurate _⟩
  case release => obtain ⟨_,_,_,_,rfl,rfl⟩ := ran; exact ⟨_, .head _, forgetRow accurate _⟩
  case cleanup =>
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨_, .head _, entryHolds _⟩
  case save =>
    obtain ⟨_,hr,_,_,rfl,rfl⟩ := ran; exact ⟨_, .head _, keepRow accurate hr (by simp)⟩
  case restore =>
    obtain ⟨r,hr,step⟩ := ran
    split at step <;> obtain ⟨rfl,rfl⟩ := step
    · exact ⟨_, .tail _ (.head _), accurate⟩
    · rename_i _ _ read
      exact ⟨_, .head _, forgetWord (keepRow accurate hr (fun _ h => (restore_val read).trans h)) _⟩
  case views =>
    obtain ⟨r,hr,step⟩ := ran
    split at step
    · contradiction
    · rename_i owner
      have own : r.val.kind = .owner := by simpa using owner
      split at step <;> obtain ⟨rfl,rfl⟩ := step
      · exact ⟨_, .head _, keepOwner accurate hr own _⟩
      · exact ⟨_, .tail _ (.head _), accurate⟩

private theorem systemStep {x : Standard.Local} {e : Standard.Event}
    (accurate : Holds s x.1.1) (raw : exec op x.1.1 e.1.1 = some (b,y)) :
    ∃ out, (pick (yes,no) b,out) ∈ edges s (rewrite s (.prim (.inl (.system op)) yes no)) ∧ Holds out y := by
  rcases foldOp_sound (yes := yes) (no := no) ((mapArgs_sound accurate op).trans raw) with
    ⟨_,same,exec'⟩ | ⟨same,rfl⟩
  · simpa only [rewrite,same,edges] using sysEdges_sound (yes := yes) (no := no) accurate exec'
  · exact ⟨s,by simp [rewrite,same,edges],accurate⟩

private theorem unframeLeft {a : Runtime X A C E G} {d : Runtime Y B D F H}
    (h : (Link.runtime a d).prim (.inl op) (x,y) (g,w) (e,f) = some (.next b out globals)) :
    a.prim op x g e = some (.next b out.1 globals.1) := by
  rw [Link.left_effect] at h
  obtain ⟨eff,raw,eq⟩ := Option.map_eq_some'.mp h
  cases eff <;> cases eq; exact raw

private theorem frameRight {a : Runtime X A C E G} {d : Runtime Y B D F H}
    (h : (Link.runtime a d).prim (.inr op) (x,y) (g,w) (e,f) = some (.next b out globals)) :
    out.1 = x := by
  rw [Link.right_effect] at h
  obtain ⟨eff,_,eq⟩ := Option.map_eq_some'.mp h
  cases eff <;> cases eq; rfl

private theorem pickEdge (b : Bool) (yes no : Nat) (s : Facts) :
    (pick (yes,no) b,s) ∈ [(yes,s),(no,s)] := by cases b <;> simp [pick]

private theorem primStep {op : Standard.Op} (accurate : Holds s x.1.1)
    (raw : (Standard.runtime cap tk).prim op x g e = some (.next b y w)) :
    ∃ out, (pick (yes,no) b, out) ∈ edges s (rewrite s (.prim op yes no)) ∧ Holds out y.1.1 := by
  obtain ⟨⟨rows,ch⟩,rest⟩ := x
  obtain ⟨⟨⟨⟩,queue⟩,g⟩ := g
  obtain ⟨⟨ev,io⟩,event⟩ := e
  obtain ⟨y,yr⟩ := y
  obtain ⟨w,wr⟩ := w
  cases op with
  | inr op =>
    refine ⟨s, pickEdge .., ?_⟩
    change Holds s y.1
    have same : y = (rows,ch) := frameRight raw
    rw [same]
    exact accurate
  | inl op =>
    have base := unframeLeft raw
    cases op with
    | system op =>
      have ran := unframeLeft (a := System.runtime) (d := Channel.runtime cap) (f := io) base
      change (exec op rows ev).map _ = _ at ran
      obtain ⟨⟨k,z⟩,exec,eq⟩ := Option.map_eq_some'.mp ran
      cases eq
      exact systemStep (x := ((rows,ch),rest)) (e := ((ev,io),event)) accurate exec
    | channel op =>
      refine ⟨s, pickEdge .., ?_⟩
      change Holds s y.1
      have same : y.1 = rows := frameRight (a := System.runtime) (d := Channel.runtime cap) (e := ev) base
      rw [same]
      exact accurate
    | sendWord block i =>
      cases word : getWord? rows i with
      | none => simp [LinkProgram.runtime,word] at base
      | some v =>
        simp only [LinkProgram.runtime,word,Option.bind_some] at base
        refine ⟨s, pickEdge .., ?_⟩
        simpa only [frameRight (a := System.runtime) (d := Channel.runtime cap) (e := ev) base] using accurate
    | recvWord block i =>
      cases received : (Channel.runtime cap).prim (.recv block .word) ch queue io with
      | none => simp [LinkProgram.runtime, Link.right_effect, received] at base
      | some eff =>
        cases eff with
        | wait => simp [LinkProgram.runtime, Link.right_effect, received] at base; cases base
        | next arm loc global =>
          cases arm with
          | false =>
            simp [LinkProgram.runtime, Link.right_effect, received] at base
            change some (Effect.next false (rows,loc) ((),global)) = _ at base
            cases base
            exact ⟨_, .tail _ (.head _), accurate⟩
          | true =>
            simp [LinkProgram.runtime, Link.right_effect, received] at base
            change (do let .word v ← loc.last | none
                       some (Effect.next true (putWord rows i v,loc) ((),global))) = _ at base
            cases last : loc.last with
            | none => simp [last] at base
            | some val =>
              cases val <;> simp [last] at base
              obtain ⟨rfl,rfl,rfl⟩ := base
              exact ⟨_, .head _, forgetWord accurate _⟩

/-- Local control flow inside one invocation. A call can return any values in
its assigned prefix. A fork can return any values in either child. Waiting
at a primitive leaves both the PC and the word facts unchanged. -/
inductive Advance : Statement → State → Nat → State → Prop where
  | prim {x y : Standard.Local} {g h : Standard.Shared bits}
      (took : (Standard.runtime cap tk).prim op x g e = some (.next b y h)) :
      Advance (.prim op yes no) x.1.1 (pick (yes,no) b) y.1.1
  | jump : Advance (.jump target) x target x
  | branch (b : Bool) : Advance (.branch yes no) x (pick (yes,no) b) x
  | call {args returned frame : State} (b : Bool) (aw : args.length = cut.1.1) (rw : returned.length = cut.1.1) :
      Advance (.call cut callee yes no) (args ++ frame) (pick (yes,no) b) (returned ++ frame)
  | fork (b : Bool) : Advance (.fork cut l r yes no) x (pick (yes,no) b) y

private theorem splitFirst {a : Runtime X A C E G} {d : Runtime Y B K F W}
    (raw : (Link.runtime a d).split k x = some (l,r)) : a.split k.1 x.1 = some (l.1,r.1) := by
  change (a.split k.1 x.1 >>= _) = _ at raw
  obtain ⟨⟨_,_⟩,left,next⟩ := Option.bind_eq_some.mp raw
  obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some.mp next
  cases eq; exact left

private theorem joinFirst {a : Runtime X A C E G} {d : Runtime Y B K F W}
    (raw : (Link.runtime a d).join k l r = some x) : a.join k.1 l.1 r.1 = some x.1 := by
  change (a.join k.1 l.1 r.1 >>= _) = _ at raw
  obtain ⟨_,left,next⟩ := Option.bind_eq_some.mp raw
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp next
  cases eq; exact left

/-- The checked callee returns the same bank territory it received. Its width
therefore agrees with the cut, so the caller's scalar suffix keeps its indices. -/
theorem checkedCall {cap : Nat} {tk : Publish.Ticket bits}
    (split : (Standard.runtime cap tk).split cut x = some (args,frame))
    (joined : (Standard.runtime cap tk).join cut returned frame = some y)
    (enter : System.Rep d t args.1.1) (leave : System.Rep d u returned.1.1) :
    Advance (.call cut callee yes no) x.1.1 (pick (yes,no) b) y.1.1 := by
  have parts : (LinkProgram.runtime cap).split cut.1 x.1 = some (args.1,frame.1) := splitFirst split
  have divided : System.divide cut.1.1 x.1.1 = some (args.1.1,frame.1.1) := splitFirst parts
  unfold divide at divided
  split at divided <;> simp at divided
  rename_i bound
  obtain ⟨argEq,frameEq⟩ := divided
  have input : args.1.1 ++ frame.1.1 = x.1.1 := by rw [← argEq, ← frameEq, List.take_append_drop]
  have width : args.1.1.length = cut.1.1 := by rw [← argEq, List.length_take_of_le bound]
  have retWidth : returned.1.1.length = args.1.1.length := by
    simpa [banks] using leave.bankPerm.length_eq.trans enter.bankPerm.length_eq.symm
  have glued : (LinkProgram.runtime cap).join cut.1 returned.1 frame.1 = some y.1 := joinFirst joined
  have output : some (returned.1.1 ++ frame.1.1) = some y.1.1 := joinFirst glued
  rw [← input, ← Option.some.inj output]
  exact .call b width (retWidth.trans width)

private theorem advance_sound (took : Advance stmt x dst y) (accurate : Holds s x) :
    ∃ out, (dst,out) ∈ edges s (rewrite s stmt) ∧ Holds out y := by
  cases took with
  | prim raw => exact primStep accurate raw
  | jump => exact ⟨_,.head _,accurate⟩
  | branch b => exact ⟨_,pickEdge b ..,accurate⟩
  | call b aw rw =>
    refine ⟨_,pickEdge b ..,frameHolds accurate ?_⟩
    intro i beyond
    rw [List.getElem?_append_right (rw ▸ beyond), List.getElem?_append_right (aw ▸ beyond), aw, rw]
  | fork b => exact ⟨_,pickEdge b ..,entryHolds _⟩

/-- A visit starts with arbitrary procedure inputs and includes all of that
invocation's control-flow joins and loop backedges. Each callee or tail entry
starts a fresh visit at PC zero. -/
def VisitBlock (p : Proc Standard.Ctx Standard.Op Standard.Cut) (start : State) (pc : Nat) (x : State) : Prop :=
  Visit (fun pc x dst y => ∃ stmt, (statements p)[pc]? = some stmt ∧ Advance stmt x dst y) start pc x

private theorem rewrite_next {x : Standard.Local} {g : Standard.Shared bits} (accurate : Holds s x.1.1)
    (took : dispatch (Standard.runtime cap tk) turn f pc x g stmt = some result) :
    dispatch (Standard.runtime cap tk) turn f pc x g (rewrite s stmt) = some result := by
  cases stmt <;> try exact took
  case step op yes no =>
    cases op with
    | inr _ => exact took
    | inl op =>
      cases op <;> try exact took
      case system op =>
        have raw := took
        rw [dispatchSys_eq] at raw
        obtain ⟨⟨b,y⟩,ran,_⟩ := Option.map_eq_some'.mp raw
        exact (rewrite_sound accurate ran).trans took

/-- Every visited source block is present in the native plan. Its chosen
instruction takes the same turn in the raw standard machine, including the
resulting PC, every local row and library state, and the shared store. -/
theorem optimize_on_visit (p : Proc Standard.Ctx Standard.Op Standard.Cut) {x : Standard.Local} {g : Standard.Shared bits}
    (visit : VisitBlock p start pc x.1.1) (located : (statements p)[pc]? = some stmt)
    (took : dispatch (Standard.runtime cap tk) turn f pc x g stmt = some result) :
    ∃ compiled, (optimize p)[pc]? = some (some compiled) ∧
      dispatch (Standard.runtime cap tk) turn f pc x g compiled = some result := by
  unfold optimize
  cases solved : forward (statements p).size (Array.replicate p.entry.1.1.length none) meet (transfer (statements p)) with
  | none => exact ⟨stmt,by simp [solved,located],took⟩
  | some a =>
    have ed : ∀ {pc s x dst y}, Holds s x →
        (∃ stmt, (statements p)[pc]? = some stmt ∧ Advance stmt x dst y) →
        ∃ out, (dst,out) ∈ transfer (statements p) pc s ∧ Holds out y := by
      rintro pc s x dst y accurate ⟨ins,atPC,ran⟩
      simpa only [transfer,atPC,Option.elim] using advance_sound ran accurate
    obtain ⟨s,atPC,accurate⟩ := facts_on_visit (meaning := Holds) solved (entryHolds _)
      (fun eq valid => beq_iff_eq.mp eq ▸ meetHolds valid) ed visit
    refine ⟨rewrite s stmt,?_,rewrite_next accurate took⟩
    simp only [solved]
    exact Array.getElem?_zipWith_eq_some.mpr ⟨stmt,some s,located,Option.join_eq_some.mp atPC,rfl⟩

end Vive.Optimize.Constants
