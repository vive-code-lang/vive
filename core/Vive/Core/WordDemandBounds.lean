import Vive.Core.WordDemand
import Vive.Core.StoredWordBounds
import Vive.Core.LowWordBounds
import Vive.Core.CopyBytes.Access

namespace Vive.Core.WordDemand
open Reference

/-- The value of a C local immediately after its assignment. -/
def stored (mask : Mask) (i : Nat) (x : UInt64) :=
  if narrow mask i then x.toUInt32.toUInt64 else x

def operand (mask : Mask) : Arg → UInt64 → UInt64
  | .lit _, x => x
  | .reg i, x => stored mask i x

private theorem low_operand (mask : Mask) (a : Arg) (x : UInt64) :
    (operand mask a x).toUInt32 = x.toUInt32 := by
  cases a with
  | lit => rfl
  | reg i =>
    change (if narrow mask i then x.toUInt32.toUInt64 else x).toUInt32 = x.toUInt32
    split
    · exact UInt32.toUInt32_toUInt64 _
    · rfl

theorem reads_of_valid (h : valid mask bounds pc (.step op yes no)) :
    ∃ uses, reads op = some uses ∧ ∀ use ∈ uses, permitted mask bounds pc use = true := by
  simp only [valid] at h
  cases chosen : reads op with
  | none => simp [chosen] at h
  | some uses => exact ⟨uses,rfl,List.all_eq_true.mp (by simpa [chosen] using h)⟩

theorem Certificate.reads_at (c : Certificate p bounds) (atPC : p.code[pc]? = some (.step op yes no)) :
    ∃ uses, reads op = some uses ∧ ∀ use ∈ uses, permitted c.mask bounds pc use = true :=
  reads_of_valid (c.checked atPC)

private theorem normalized {x : UInt64} (fit : x.toNat < 2^32) : x.toUInt32.toUInt64 = x := by
  apply UInt64.toNat_inj.mp
  simp [Nat.mod_eq_of_lt fit]

/-- A high-bit observation has its exact source value, including reads reached
    by a refusal edge. -/
theorem operand_on_visit (bounds : StoredWord.Plan p)
    (reach : Analysis.Visit (RawStep p policy) start pc slots)
    (read : readArg slots a = .ok x)
    (allowed : permitted mask bounds pc (a,need) = true)
    (full : match need with | .full => True | .result dst => narrow mask dst = false) :
    operand mask a x = x := by
  cases a with
  | lit => rfl
  | reg i =>
    by_cases keep : narrow mask i = true
    · have bound : fits bounds pc i = true := by
        cases need <;> simpa [permitted,keep,full] using allowed
      cases hit : bounds.bound? pc i with
      | none => simp [fits,hit] at bound
      | some cap =>
        have small : cap < 2^32 := by simpa [fits,hit] using bound
        have hx := bounds.upper_on_visit reach (a := .reg i) hit read
        simpa only [operand,stored,keep,if_true] using normalized (Nat.lt_of_le_of_lt hx small)
    · simp [operand,stored,keep]

def projectCell (mask : Mask) (i : Nat) : Option Value → Option Value
  | some (.word x) => some (.word (stored mask i x))
  | other => other

def project (mask : Mask) (slots : Slots) := slots.mapIdx (projectCell mask)

theorem project_read (mask : Mask) (read : readArg s a = .ok x) :
    readArg (project mask s) a = .ok (operand mask a x) := by
  cases a with
  | lit k => simpa [readArg,operand] using read
  | reg i =>
    apply readArg_reg_iff.mpr
    simp [project,projectCell,operand,readArg_reg_iff.mp read]

theorem project_set (mask : Mask) (s : Slots) (i : Nat) (v : Option Value) :
    project mask (s.set! i v) = (project mask s).set! i (projectCell mask i v) := by
  apply Array.ext_getElem?
  intro j
  by_cases same : i = j
  · subst j
    simp [project,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self]
  · simp [project,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same]

private theorem stored_twice (mask : Mask) (i : Nat) (x : UInt64) :
    stored mask i (stored mask i x) = stored mask i x := by
  unfold stored
  split <;> simp only [UInt32.toUInt32_toUInt64]

theorem project_twice (mask : Mask) (s : Slots) : project mask (project mask s) = project mask s := by
  apply Array.ext_getElem?
  intro i
  simp only [project,Array.getElem?_mapIdx]
  cases s[i]? with
  | none => rfl
  | some v =>
    cases v with
    | none => rfl
    | some v =>
      cases v <;> simp [projectCell,stored_twice]

/-- Changing the representation of a frame preserves its projection.
    Low bits always agree. Exact reads may also use bounds at this PC. -/
private structure Inputs (mask : Mask) (bounds : StoredWord.Plan p) (pc : Nat)
    (s t : Slots) (readValue : Arg → UInt64 → UInt64) : Prop where
  projected : project mask t = project mask s
  read : ∀ {a x}, readArg s a = .ok x → readArg t a = .ok (readValue a x)
  low : ∀ {a x}, readArg s a = .ok x → (readValue a x).toUInt32 = x.toUInt32
  exact : ∀ {a x need}, readArg s a = .ok x → permitted mask bounds pc (a,need) = true →
    (match need with | .full => True | .result dst => narrow mask dst = false) → readValue a x = x

private theorem Inputs.whole (input : Inputs mask (p := p) bounds pc s t values)
    (read : readArg s a = .ok x) (allowed : permitted mask bounds pc (a,.full) = true) :
    readArg t a = .ok x := by
  rw [input.read read, input.exact read allowed trivial]

private theorem visited (mask : Mask) (bounds : StoredWord.Plan p)
    (reach : Analysis.Visit (RawStep p policy) start pc s) :
    Inputs mask bounds pc s (project mask s) (operand mask) where
  projected := project_twice ..
  read := project_read mask
  low _ := low_operand ..
  exact := by
    intro a x need read allowed whole
    cases need <;> exact operand_on_visit bounds reach read allowed whole

private theorem corresponding (same : project mask t = project mask s) (hit : s[i]? = some (some v)) :
    ∃ u, t[i]? = some (some u) ∧ projectCell mask i (some u) = projectCell mask i (some v) := by
  have row := congrArg (fun xs : Slots => xs[i]?) same
  simp only [project,Array.getElem?_mapIdx,hit,Option.map_some] at row
  cases got : t[i]? with
  | none => simp [got] at row
  | some u =>
    cases u with
    | none => cases v <;> simp [got,projectCell] at row
    | some u => exact ⟨u,rfl,by simpa [got] using row⟩

/-- Related frames agree on every live nonword value. -/
private theorem related_live (same : project mask t = project mask s) (read : liveAt s i = .ok v)
    (other : (v matches .word _) = false) : liveAt t i = .ok v := by
  obtain ⟨u,got,cell⟩ := corresponding same (Slots.present.mp (liveAt_iff.mp read))
  have fixed : projectCell mask i (some v) = some v := by cases v <;> first | rfl | contradiction
  rw [fixed] at cell
  have eq : u = v := by
    unfold projectCell at cell
    split at cell
    · cases cell; contradiction
    · exact Option.some.inj cell
  subst u
  exact liveAt_iff.mpr (Slots.present.mpr got)

private theorem related_view (same : project mask t = project mask s) (read : readByteView s src = .ok v) :
    readByteView t src = .ok v :=
  readByteView_iff.mpr (liveAt_iff.mp (related_live same (liveAt_iff.mpr (readByteView_iff.mp read)) rfl))

theorem project_view (mask : Mask) (read : readByteView s src = .ok v) :
    readByteView (project mask s) src = .ok v := related_view (project_twice mask s) read

private theorem related_length (same : project mask t = project mask s) (read : readLength s src = .ok n) :
    readLength t src = .ok n := by
  obtain ⟨v,live,sized⟩ := Result.bind_ok read
  have kept := related_live same live (by cases v <;> first | rfl | contradiction)
  exact (readLength_congr (kept.trans live.symm)).trans read

private theorem corresponding_read (same : project mask t = project mask s) (read : readArg s a = .ok x) :
    ∃ y, readArg t a = .ok y ∧ operand mask a y = operand mask a x := by
  cases a with
  | lit k => exact ⟨x,read,rfl⟩
  | reg i =>
    obtain ⟨u,got,cell⟩ := corresponding same (readArg_reg_iff.mp read)
    cases u <;> simp only [projectCell,Option.some.injEq,reduceCtorEq] at cell
    case word y => exact ⟨y,readArg_reg_iff.mpr got,Value.word.inj cell⟩

/-- Without range assumptions the source and carrier can differ in any
    upper bits that disappear under projection. -/
private theorem unbounded (p : CheckedProc) (pc : Nat) (same : project mask t = project mask s) :
    ∃ readValue, Inputs mask (none : StoredWord.Plan p) pc s t readValue := by
  let f := fun a (_ : UInt64) => (readArg t a).toOption.getD 0
  have pair {a x} (read : readArg s a = .ok x) :
      readArg t a = .ok (f a x) ∧ operand mask a (f a x) = operand mask a x := by
    obtain ⟨y,got,eq⟩ := corresponding_read same read
    simpa [f,got,Except.toOption] using eq
  refine ⟨f,same,fun read => (pair read).1,?_,?_⟩
  · intro a x read
    simpa only [low_operand] using congrArg UInt64.toUInt32 (pair read).2
  · intro a x need read permit whole
    have eq := (pair read).2
    cases a with
    | lit k => exact eq
    | reg i =>
      have wide : narrow mask i = false := by
        cases need <;> simpa [permitted,fits,StoredWord.Plan.bound?,whole] using permit
      simpa [operand,stored,wide] using eq

private theorem low_result {x y : UInt64} (low : x.toUInt32 = y.toUInt32)
    (whole : narrow mask dst = false → x = y) : stored mask dst x = stored mask dst y := by
  by_cases n : narrow mask dst = true
  · simp only [stored,n,if_true,low]
  · rw [whole (Bool.eq_false_iff.mpr n)]

private theorem count_eq {x y : UInt64} (low : x.toUInt32 = y.toUInt32) : x % 64 = y % 64 := by
  apply UInt64.toNat_inj.mp
  simpa only [UInt64.toNat_mod,UInt64.reduceToNat] using
    LowWord.mod_congr low (show 64 ∣ 2^32 by decide)

private theorem shl_low {x u y : UInt64} (low : x.toUInt32 = u.toUInt32) :
    (x <<< y).toUInt32 = (u <<< y).toUInt32 := by
  apply UInt32.toNat_inj.mp
  have eq := congrArg UInt32.toNat low
  simp only [UInt64.toNat_toUInt32] at eq ⊢
  simp only [UInt64.toNat_shiftLeft,Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64),Nat.shiftLeft_eq]
  rw [Nat.mul_mod,Nat.mul_mod u.toNat,eq]

private theorem small_literal (input : Inputs mask (p := p) bounds pc s t values)
    (small : LowWord.smallMask a = true) (read : readArg s a = .ok x) :
    values a x = x ∧ x.toNat < 2^32 := by
  cases a with
  | reg => contradiction
  | lit k =>
    change Except.ok k = Except.ok x at read
    have literal : values (.lit k) x = x :=
      Except.ok.inj ((input.read (a := .lit k) read).symm.trans read)
    cases read
    exact ⟨literal,of_decide_eq_true small⟩

private theorem masked_value (input : Inputs mask (p := p) bounds pc s t values)
    (masked : LowWord.masked f a b = true)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y) :
    f.eval (values a x) (values b y) = f.eval x y := by
  cases f <;> try contradiction
  change (LowWord.smallMask a || LowWord.smallMask b) = true at masked
  change values a x &&& values b y = x &&& y
  rcases Bool.or_eq_true_iff.mp masked with l | r
  · obtain ⟨exactMask,small⟩ := small_literal input l left
    rw [exactMask,UInt64.and_comm x,UInt64.and_comm x y]
    exact LowWord.mask_congr (input.low right) small
  · obtain ⟨exactMask,small⟩ := small_literal input r right
    rw [exactMask]
    exact LowWord.mask_congr (input.low left) small

private theorem binary_inputs (input : Inputs mask (p := p) bounds pc s t values)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y)
    (found : reads (.bin f dst a b) = some uses)
    (ok : ∀ use ∈ uses, permitted mask bounds pc use = true) :
    stored mask dst (f.eval (values a x) (values b y)) = stored mask dst (f.eval x y) := by
  by_cases masked : LowWord.masked f a b = true
  · rw [masked_value input masked left right]
  by_cases signed : LowWord.signedLow f = true
  · cases f <;> try contradiction
    exact congrArg (stored mask dst) (LowWord.shift_congr signed (input.low left) (input.low right))
  by_cases modular : LowWord.modular f = true
  · have eq : [(a,Need.result dst), (b,.result dst)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    apply low_result (LowWord.modular_congr modular (input.low left) (input.low right))
    intro wide
    rw [input.exact (need := .result dst) left (ok _ (by simp)) wide,input.exact (need := .result dst) right (ok _ (by simp)) wide]
  cases f with
  | add | sub | mul | bor | band | xor => exact False.elim (modular rfl)
  | shl =>
    have eq : [(a,Need.result dst)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    simp only [IR.Bin.eval,count_eq (input.low right)]
    apply low_result (shl_low (input.low left))
    intro wide
    rw [input.exact (need := .result dst) left (ok _ (by simp)) wide]
  | shr =>
    have eq : [(a,Need.full)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    rw [input.exact (need := .full) left (ok _ (by simp)) trivial]
    simp only [IR.Bin.eval,count_eq (input.low right)]
  | ashr width =>
    cases width <;> first | exact False.elim (signed rfl) | skip
    have eq : [(a,Need.full)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    rw [input.exact (need := .full) left (ok _ (by simp)) trivial]
    have count := LowWord.mod_congr (input.low right) (show 64 ∣ 2^32 by decide)
    simp only [IR.Bin.eval,IR.WordWidth.signedShift,Id.run,IR.WordWidth.bits,count]
  | mulHi | order | lanes =>
    have eq : [(a,Need.full),(b,.full)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    rw [input.exact (need := .full) left (ok _ (by simp)) trivial,input.exact (need := .full) right (ok _ (by simp)) trivial]

/-- After storing its destination, each word operation agrees with the original
    instruction on an actual reachable frame. This includes full-width products,
    comparisons and large shift counts when those outputs are observed. -/
theorem binary_on_visit (bounds : StoredWord.Plan p)
    (reach : Analysis.Visit (RawStep p policy) start pc s)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y)
    (found : reads (.bin f dst a b) = some uses)
    (ok : ∀ use ∈ uses, permitted mask bounds pc use = true) :
    stored mask dst (f.eval (operand mask a x) (operand mask b y)) = stored mask dst (f.eval x y) :=
  binary_inputs (visited mask bounds reach) left right found ok

private theorem updated (same : project mask t = project mask s) (dst : Nat)
    (eq : stored mask dst u = stored mask dst v) :
    project mask (t.set! dst (some (.word u))) = project mask (s.set! dst (some (.word v))) := by
  simp only [project_set,same,projectCell,eq]

private theorem step_inputs (input : Inputs mask (p := p) bounds pc s t values)
    (found : reads op = some uses) (ok : ∀ use ∈ uses, permitted mask bounds pc use = true)
    (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy t mem op = .ok alt ∧
      alt.ok = out.ok ∧ alt.mem = out.mem ∧ project mask alt.slots = project mask out.slots := by
  cases op <;> try contradiction
  case clear i =>
    cases run
    refine ⟨⟨true,t.set! i none,mem⟩,rfl,rfl,rfl,?_⟩
    change project mask (t.set! i none) = project mask (s.set! i none)
    rw [project_set, project_set, input.projected]
  case set dst a =>
    obtain ⟨x,read,done⟩ := Result.bind_ok run
    cases done
    have eq : [(a,Need.result dst)] = uses := by simpa [reads] using found
    subst uses
    have same := low_result (input.low read) (input.exact (need := .result dst) read (ok _ (by simp)))
    exact ⟨⟨true,t.set! dst (some (.word (values a x))),mem⟩,
      by simp [runOp,input.read read,bind,pure,Except.bind,Except.pure],rfl,rfl,updated input.projected _ same⟩
  case bin f dst a b =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    have same := binary_inputs input left right found ok
    refine ⟨⟨true,t.set! dst (some (.word (f.eval (values a x) (values b y)))),mem⟩,
      by simp [runOp,input.read left,input.read right,bind,pure,Except.bind,Except.pure],
      rfl,rfl,updated input.projected _ same⟩
  case countZeros side dst a =>
    obtain ⟨x,read,done⟩ := Result.bind_ok run
    cases done
    have eq : [(a,Need.full)] = uses := by simpa [reads] using found
    subst uses
    have arg := input.whole read (ok _ (by simp))
    exact ⟨⟨true,t.set! dst (some (.word (side.count x))),mem⟩,
      by simp [runOp,arg,bind,pure,Except.bind,Except.pure],rfl,rfl,updated input.projected _ rfl⟩
  case divmod q r a b =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    have eq : [(a,Need.full),(b,.full)] = uses := by simpa [reads] using found
    subst uses
    have ra := input.whole left (ok _ (by simp))
    have rb := input.whole right (ok _ (by simp))
    simp only [runOp,ra,rb,bind,pure,Except.bind,Except.pure]
    dsimp only at done
    split at done <;> rename_i edge <;> cases done <;> simp only [edge,↓reduceIte]
    · exact ⟨_,rfl,rfl,rfl,input.projected⟩
    · exact ⟨_,rfl,rfl,rfl,by simp only [project_set,input.projected]⟩
  case cmp f a b =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    have eq : [(a,Need.full),(b,.full)] = uses := by simpa [reads] using found
    subst uses
    have ra := input.whole left (ok _ (by simp))
    have rb := input.whole right (ok _ (by simp))
    exact ⟨⟨f.eval x y,t,mem⟩,by simp [runOp,ra,rb,bind,pure,Except.bind,Except.pure],rfl,rfl,input.projected⟩
  case select f dst a b yesArg noArg =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run
    obtain ⟨y,right,more⟩ := Result.bind_ok more
    obtain ⟨v,picked,done⟩ := Result.bind_ok more
    cases done
    have eq : [(a,Need.full),(b,.full),(yesArg,.result dst),(noArg,.result dst)] = uses := by simpa [reads] using found
    subst uses
    have ra := input.whole left (ok _ (by simp))
    have rb := input.whole right (ok _ (by simp))
    let selected := if f.eval x y then yesArg else noArg
    have read : readArg s selected = .ok v := picked
    have valid := ok (selected, .result dst) (by dsimp [selected]; split <;> simp)
    have same := low_result (input.low read) (input.exact read valid)
    have final := input.read read
    refine ⟨⟨true,t.set! dst (some (.word (values selected v))),mem⟩,
      ?_,rfl,rfl,updated input.projected _ same⟩
    dsimp only [selected] at final
    simp only [runOp,ra,rb,bind,pure,Except.bind,Except.pure,final,selected]
  case len dst src =>
    obtain ⟨n,read,done⟩ := Result.bind_ok run
    cases done
    exact ⟨⟨true,t.set! dst (some (.word n.toUInt64)),mem⟩,
      by simp [runOp,related_length input.projected read,bind,pure,Except.bind,Except.pure],rfl,rfl,updated input.projected _ rfl⟩
  case byteLoad dst src idx layout =>
    obtain ⟨v,get,more⟩ := Result.bind_ok run
    obtain ⟨off,read,_⟩ := Result.bind_ok more
    have eq : [(idx,Need.full)] = uses := by simpa [reads] using found
    subst uses
    have arg := input.whole read (ok _ (by simp))
    rw [EqualFields.checked_load get read] at run
    cases run
    refine ⟨_,EqualFields.checked_load (related_view input.projected get) arg,rfl,rfl,?_⟩
    dsimp only
    split
    · exact updated input.projected _ rfl
    · exact input.projected
  case octetLoad dst src idx layout =>
    obtain ⟨view,get,more⟩ := Result.bind_ok run
    cases view <;> try cases more
    case slice cells first stop =>
      obtain ⟨off,read,done⟩ := Result.bind_ok more
      have eq : [(idx,Need.full)] = uses := by simpa [reads] using found
      subst uses
      have arg := input.whole read (ok _ (by simp))
      have view := related_live input.projected get rfl
      dsimp only at done
      split at done <;> rename_i edge
      · cases done
        exact ⟨⟨false,t,mem⟩,
          by simp [runOp,view,arg,edge,bind,pure,Except.bind,Except.pure],rfl,rfl,input.projected⟩
      · obtain ⟨skip,_,rest⟩ := Result.bind_ok done
        cases skip
        obtain ⟨word,loaded,final⟩ := Result.bind_ok rest
        cases final
        simp [bind,pure,Except.bind,Except.pure,throw,MonadExceptOf.throw] at loaded
        exact ⟨⟨true,t.set! dst (some (.word word)),mem⟩,
          by simp [runOp,view,arg,edge,loaded,bind,pure,Except.bind,Except.pure],rfl,rfl,updated input.projected _ rfl⟩
  case octetFind dst src j reverse =>
    obtain ⟨view,get,more⟩ := Result.bind_ok run
    cases view <;> try cases more
    case slice cells first stop =>
      obtain ⟨v,read,done⟩ := Result.bind_ok more
      cases v <;> try cases done
      case octet needle =>
        have view := related_live input.projected get rfl
        have byte := related_live input.projected read rfl
        cases hit : octetSearchIndex cells first stop needle reverse with
        | none =>
          simp [hit,pure,Except.pure] at done
          subst out
          exact ⟨⟨false,t,mem⟩,
            by simp [runOp,view,byte,hit,bind,pure,Except.bind,Except.pure],rfl,rfl,input.projected⟩
        | some i =>
          simp [hit,pure,Except.pure] at done
          subst out
          exact ⟨⟨true,t.set! dst (some (.word i.toUInt64)),mem⟩,
            by simp [runOp,view,byte,hit,bind,pure,Except.bind,Except.pure],rfl,rfl,updated input.projected _ rfl⟩
  case byteStore src idx a layout =>
    obtain ⟨v,get,more⟩ := Result.bind_ok run
    obtain ⟨off,index,more⟩ := Result.bind_ok more
    obtain ⟨x,read,done⟩ := Result.bind_ok more
    have eq : [(idx,Need.full),(a,.full)] = uses := by simpa [reads] using found
    subst uses
    have ri := input.whole index (ok _ (by simp))
    have ra := input.whole read (ok _ (by simp))
    rw [RepeatedStores.checked_store get index read] at run
    cases run
    exact ⟨_,RepeatedStores.checked_store (related_view input.projected get) ri ra,rfl,rfl,input.projected⟩

/-- A successful primitive interpreter step on narrowed locals has the same
    edge, memory and projected output frame. This includes primitive refusal. -/
theorem step_of_reads {bounds : StoredWord.Plan p} {mask : Mask}
    (reach : Analysis.Visit (RawStep p policy) start pc s)
    (found : reads op = some uses) (ok : ∀ use ∈ uses, permitted mask bounds pc use = true)
    (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy (project mask s) mem op = .ok alt ∧
      alt.ok = out.ok ∧ alt.mem = out.mem ∧ project mask alt.slots = project mask out.slots :=
  step_inputs (visited mask bounds reach) found ok run

/-- A mask checked without range facts permits arbitrary differences in
    the discarded bits, even at unreachable instructions. The projected
    frames still agree after the step, including on primitive refusal. -/
theorem Certificate.step_without_bounds {pc : Nat} (c : Certificate p none)
    (same : project c.mask t = project c.mask s) (atPC : p.code[pc]? = some (.step op yes no))
    (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy t mem op = .ok alt ∧
      alt.ok = out.ok ∧ alt.mem = out.mem ∧ project c.mask alt.slots = project c.mask out.slots := by
  obtain ⟨_,input⟩ := unbounded p pc same
  obtain ⟨_,found,ok⟩ := c.reads_at atPC
  exact step_inputs input found ok run

theorem Certificate.step_on_visit (c : Certificate p bounds)
    (reach : Analysis.Visit (RawStep p policy) start pc s)
    (atPC : p.code[pc]? = some (.step op yes no))
    (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy (project c.mask s) mem op = .ok alt ∧
      alt.ok = out.ok ∧ alt.mem = out.mem ∧ project c.mask alt.slots = project c.mask out.slots := by
  obtain ⟨uses,found,ok⟩ := c.reads_at atPC
  exact step_of_reads reach found ok run

theorem exact_operand (bounds : StoredWord.Plan p)
    (reach : Reachable program policy root args initial p pc slots)
    (read : readArg slots a = .ok x)
    (allowed : permitted mask bounds pc (a,need) = true)
    (full : match need with | .full => True | .result dst => narrow mask dst = false) :
    operand mask a x = x := by
  obtain ⟨_,trace⟩ := reach.history
  exact operand_on_visit bounds trace.toRaw read allowed full

theorem binary_result (bounds : StoredWord.Plan p)
    (reach : Reachable prog policy root args initial p pc s)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y)
    (found : reads (.bin f dst a b) = some uses)
    (ok : ∀ use ∈ uses, permitted mask bounds pc use = true) :
    stored mask dst (f.eval (operand mask a x) (operand mask b y)) = stored mask dst (f.eval x y) := by
  obtain ⟨_,trace⟩ := reach.history
  exact binary_on_visit bounds trace.toRaw left right found ok

theorem Certificate.reference_step (c : Certificate p bounds)
    (reach : Reachable program policy root args initial p pc s)
    (atPC : p.code[pc]? = some (.step op yes no))
    (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy (project c.mask s) mem op = .ok alt ∧
      alt.ok = out.ok ∧ alt.mem = out.mem ∧ project c.mask alt.slots = project c.mask out.slots := by
  obtain ⟨_,trace⟩ := reach.history
  exact Certificate.step_on_visit c trace.toRaw atPC run

theorem Certificate.formal (c : Certificate p bounds) (formal : i < p.decl.args.length) :
    narrow c.mask i = false := by
  obtain ⟨pick,equal⟩ := c.privateLocals
  rw [equal,localMask_formal formal]

theorem Certificate.selected_word (c : Certificate p bounds) (chosen : i ∈ c.locals) : LocalWord p i := by
  obtain ⟨_,mark⟩ := List.mem_filter.mp chosen
  obtain ⟨pick,equal⟩ := c.privateLocals
  rw [equal,narrow_localMask] at mark
  exact mark.1

theorem Certificate.returned_arg (c : Certificate p bounds) (formal : i < p.decl.args.length) :
    (project c.mask s)[i]? = s[i]? := by
  simp only [project,Array.getElem?_mapIdx]
  cases s[i]? with
  | none => rfl
  | some val =>
    cases val with
    | none => rfl
    | some v => cases v <;> simp [projectCell,stored,c.formal formal]

theorem Certificate.formals_agree (c : Certificate p bounds) (same : project c.mask t = project c.mask s)
    (formal : i < p.decl.args.length) : t[i]? = s[i]? := by
  rw [← c.returned_arg (s := t) formal, ← c.returned_arg (s := s) formal, same]

theorem Certificate.entry (c : Certificate p bounds) (arity : args.size = p.decl.args.length) :
    project c.mask (entrySlots p args) = entrySlots p args := by
  apply Array.ext_getElem?
  intro i
  by_cases formal : i < args.size
  · exact c.returned_arg (by simpa [arity] using formal)
  · simp only [project,Array.getElem?_mapIdx]
    cases read : (entrySlots p args)[i]? with
    | none => rfl
    | some slot =>
      cases slot with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        exact (entry_local_not_word p args i (Nat.le_of_not_gt formal) _ read).elim

end Vive.Core.WordDemand
