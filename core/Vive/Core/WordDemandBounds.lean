import Vive.Core.WordDemand
import Vive.Core.StoredWordBounds
import Vive.Core.LowWordBounds
import Vive.Core.FieldSlice
import Vive.Core.RepeatedStoreBounds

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
    ∃ uses, reads op = some uses ∧ ∀ use ∈ uses, permitted c.mask bounds pc use = true := by
  obtain ⟨h,eq⟩ := Array.getElem?_eq_some_iff.mp atPC
  have ok := List.all_eq_true.mp c.checked pc (List.mem_range.mpr h)
  apply reads_of_valid
  simpa [getElem!_pos p.code pc h,eq] using ok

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
    cases h : s[i]? with
    | none => simp [readArg,liveAt,h,bind,Except.bind,throw,MonadExceptOf.throw] at read
    | some v =>
      cases v with
      | none => simp [readArg,liveAt,h,bind,Except.bind,throw,MonadExceptOf.throw] at read
      | some v =>
        cases v <;> simp [readArg,liveAt,h,bind,pure,Except.bind,Except.pure,throw,MonadExceptOf.throw] at read
        subst x
        simp [project,projectCell,readArg,liveAt,h,operand,bind,pure,Except.bind,Except.pure]

theorem project_set (mask : Mask) (s : Slots) (i : Nat) (v : Option Value) :
    project mask (s.set! i v) = (project mask s).set! i (projectCell mask i v) := by
  apply Array.ext_getElem?
  intro j
  by_cases same : i = j
  · subst j
    simp [project,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self]
  · simp [project,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same]

private theorem low_result {x y : UInt64} (low : x.toUInt32 = y.toUInt32)
    (whole : narrow mask dst = false → x = y) : stored mask dst x = stored mask dst y := by
  by_cases n : narrow mask dst = true
  · simp only [stored,n,if_true,low]
  · rw [whole (Bool.eq_false_iff.mpr n)]

private theorem count_eq (mask : Mask) (arg : Arg) (x : UInt64) : operand mask arg x % 64 = x % 64 := by
  apply UInt64.toNat_inj.mp
  simpa only [UInt64.toNat_mod,UInt64.reduceToNat] using
    LowWord.mod_congr (low_operand mask arg x) (show 64 ∣ 2^32 by decide)

private theorem shl_low {x u y : UInt64} (low : x.toUInt32 = u.toUInt32) :
    (x <<< y).toUInt32 = (u <<< y).toUInt32 := by
  apply UInt32.toNat_inj.mp
  have eq := congrArg UInt32.toNat low
  simp only [UInt64.toNat_toUInt32] at eq ⊢
  simp only [UInt64.toNat_shiftLeft,Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64),Nat.shiftLeft_eq]
  rw [Nat.mul_mod,Nat.mul_mod u.toNat,eq]

private theorem small_literal (mask : Mask) (small : LowWord.smallMask a = true) (read : readArg s a = .ok x) :
    operand mask a x = x ∧ x.toNat < 2^32 := by
  cases a with
  | reg => contradiction
  | lit k =>
    change Except.ok k = Except.ok x at read
    cases read
    exact ⟨rfl,of_decide_eq_true small⟩

private theorem masked_value (mask : Mask) (masked : LowWord.masked f a b = true)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y) :
    f.eval (operand mask a x) (operand mask b y) = f.eval x y := by
  cases f <;> try contradiction
  change (LowWord.smallMask a || LowWord.smallMask b) = true at masked
  change operand mask a x &&& operand mask b y = x &&& y
  rcases Bool.or_eq_true_iff.mp masked with l | r
  · obtain ⟨exactMask,small⟩ := small_literal mask l left
    rw [exactMask,UInt64.and_comm x,UInt64.and_comm x y]
    exact LowWord.mask_congr (low_operand mask b y) small
  · obtain ⟨exactMask,small⟩ := small_literal mask r right
    rw [exactMask]
    exact LowWord.mask_congr (low_operand mask a x) small

/-- After storing its destination, each word operation agrees with the original
    instruction on an actual reachable frame. This includes full-width products,
    comparisons and large shift counts when those outputs are observed. -/
theorem binary_on_visit (bounds : StoredWord.Plan p)
    (reach : Analysis.Visit (RawStep p policy) start pc s)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y)
    (found : reads (.bin f dst a b) = some uses)
    (ok : ∀ use ∈ uses, permitted mask bounds pc use = true) :
    stored mask dst (f.eval (operand mask a x) (operand mask b y)) = stored mask dst (f.eval x y) := by
  by_cases masked : LowWord.masked f a b = true
  · rw [masked_value mask masked left right]
  by_cases signed : LowWord.signedLow f = true
  · cases f <;> try contradiction
    exact congrArg (stored mask dst) (LowWord.shift_congr signed (low_operand mask a x) (low_operand mask b y))
  by_cases modular : LowWord.modular f = true
  · have eq : [(a,Need.result dst), (b,.result dst)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    apply low_result (LowWord.modular_congr modular (low_operand mask a x) (low_operand mask b y))
    intro wide
    rw [operand_on_visit bounds (need := .result dst) reach left (ok _ (by simp)) wide,operand_on_visit bounds (need := .result dst) reach right (ok _ (by simp)) wide]
  cases f with
  | add | sub | mul | bor | band | xor => exact False.elim (modular rfl)
  | shl =>
    have eq : [(a,Need.result dst)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    simp only [IR.Bin.eval,count_eq]
    apply low_result (shl_low (low_operand mask a x))
    intro wide
    rw [operand_on_visit bounds (need := .result dst) reach left (ok _ (by simp)) wide]
  | shr =>
    have eq : [(a,Need.full)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    rw [operand_on_visit bounds (need := .full) reach left (ok _ (by simp)) trivial]
    simp only [IR.Bin.eval,count_eq]
  | ashr width =>
    cases width <;> first | exact False.elim (signed rfl) | skip
    have eq : [(a,Need.full)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    rw [operand_on_visit bounds (need := .full) reach left (ok _ (by simp)) trivial]
    have count := LowWord.mod_congr (low_operand mask b y) (show 64 ∣ 2^32 by decide)
    simp only [IR.Bin.eval,IR.WordWidth.signedShift,Id.run,IR.WordWidth.bits,count]
  | mulHi | order | lanes =>
    have eq : [(a,Need.full),(b,.full)] = uses := by simpa [reads,masked,signed,modular] using found
    subst uses
    rw [operand_on_visit bounds (need := .full) reach left (ok _ (by simp)) trivial,operand_on_visit bounds (need := .full) reach right (ok _ (by simp)) trivial]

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

private theorem updated (mask : Mask) (s : Slots) (dst : Nat)
    (eq : stored mask dst u = stored mask dst v) :
    project mask ((project mask s).set! dst (some (.word u))) =
      project mask (s.set! dst (some (.word v))) := by
  simp only [project_set,project_twice,projectCell,eq]

theorem project_view (mask : Mask) (read : readByteView s src = .ok v) :
    readByteView (project mask s) src = .ok v := by
  cases hit : s[src]? with
  | none => simp [readByteView,liveAt,hit,bind,Except.bind,throw,MonadExceptOf.throw] at read
  | some val =>
    cases val with
    | none => simp [readByteView,liveAt,hit,bind,Except.bind,throw,MonadExceptOf.throw] at read
    | some v' =>
      cases v' <;> simp [readByteView,liveAt,hit,bind,pure,Except.bind,Except.pure,throw,MonadExceptOf.throw] at read
      subst v
      simp [project,projectCell,readByteView,liveAt,hit,bind,pure,Except.bind,Except.pure]

private theorem project_live (mask : Mask) (read : liveAt s i = .ok v)
    (fixed : projectCell mask i (some v) = some v) : liveAt (project mask s) i = .ok v := by
  cases hit : s[i]? with
  | none => simp [liveAt,hit,throw,MonadExceptOf.throw] at read
  | some val =>
    cases val with
    | none => simp [liveAt,hit,throw,MonadExceptOf.throw] at read
    | some cell =>
      simp [liveAt,hit] at read
      subst cell
      simp [liveAt,project,hit,fixed]

private theorem project_length (mask : Mask) (read : readLength s src = .ok n) :
    readLength (project mask s) src = .ok n := by
  cases hit : s[src]? with
  | none => simp [readLength,liveAt,hit,bind,Except.bind,throw,MonadExceptOf.throw] at read
  | some val =>
    cases val with
    | none => simp [readLength,liveAt,hit,bind,Except.bind,throw,MonadExceptOf.throw] at read
    | some v =>
      cases v <;> simp [project,projectCell,readLength,liveAt,hit,bind,pure,Except.bind,Except.pure,throw,MonadExceptOf.throw] at read ⊢ <;> exact read

/-- A successful primitive interpreter step on narrowed locals has the same
    edge, memory and projected output frame. This includes primitive refusal. -/
theorem step_of_reads {bounds : StoredWord.Plan p} {mask : Mask}
    (reach : Analysis.Visit (RawStep p policy) start pc s)
    (found : reads op = some uses) (ok : ∀ use ∈ uses, permitted mask bounds pc use = true)
    (run : runOp policy s mem op = .ok out) :
    ∃ alt, runOp policy (project mask s) mem op = .ok alt ∧
      alt.ok = out.ok ∧ alt.mem = out.mem ∧ project mask alt.slots = project mask out.slots := by
  cases op <;> try contradiction
  case clear i =>
    cases run
    refine ⟨⟨true,(project mask s).set! i none,mem⟩,rfl,rfl,rfl,?_⟩
    change project mask ((project mask s).set! i none) = project mask (s.set! i none)
    rw [project_set, project_set, project_twice]
  case set dst a =>
    obtain ⟨x,read,done⟩ := Result.bind_ok run
    cases done
    have eq : [(a,Need.result dst)] = uses := by simpa [reads] using found
    subst uses
    have used : (a, Need.result dst) ∈ [(a,Need.result dst)] := by simp
    have same := low_result (low_operand mask a x)
      (fun wide => operand_on_visit bounds (need := .result dst) reach read (ok _ used) wide)
    exact ⟨⟨true,(project mask s).set! dst (some (.word (operand mask a x))),mem⟩,
      by simp [runOp,project_read mask read,bind,pure,Except.bind,Except.pure],rfl,rfl,updated _ _ _ same⟩
  case bin f dst a b =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    have same := binary_on_visit bounds reach left right found ok
    refine ⟨⟨true,(project mask s).set! dst (some (.word (f.eval (operand mask a x) (operand mask b y)))),mem⟩,
      by simp [runOp,project_read mask left,project_read mask right,bind,pure,Except.bind,Except.pure],
      rfl,rfl,updated _ _ _ same⟩
  case countZeros side dst a =>
    obtain ⟨x,read,done⟩ := Result.bind_ok run
    cases done
    have eq : [(a,Need.full)] = uses := by simpa [reads] using found
    subst uses
    have arg := project_read mask read
    rw [operand_on_visit bounds (need := .full) reach read (ok _ (by simp)) trivial] at arg
    exact ⟨⟨true,(project mask s).set! dst (some (.word (side.count x))),mem⟩,
      by simp [runOp,arg,bind,pure,Except.bind,Except.pure],rfl,rfl,updated _ _ _ rfl⟩
  case divmod q r a b =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    have eq : [(a,Need.full),(b,.full)] = uses := by simpa [reads] using found
    subst uses
    have ra := project_read mask left
    have rb := project_read mask right
    rw [operand_on_visit bounds (need := .full) reach left (ok _ (by simp)) trivial] at ra
    rw [operand_on_visit bounds (need := .full) reach right (ok _ (by simp)) trivial] at rb
    simp only [runOp,ra,rb,bind,pure,Except.bind,Except.pure]
    dsimp only at done
    split at done <;> rename_i edge <;> cases done <;> simp only [edge,↓reduceIte]
    · exact ⟨_,rfl,rfl,rfl,project_twice ..⟩
    · exact ⟨_,rfl,rfl,rfl,by simp only [project_set,project_twice]⟩
  case cmp f a b =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run
    obtain ⟨y,right,done⟩ := Result.bind_ok more
    cases done
    have eq : [(a,Need.full),(b,.full)] = uses := by simpa [reads] using found
    subst uses
    have ra := project_read mask left
    have rb := project_read mask right
    rw [operand_on_visit bounds (need := .full) reach left (ok _ (by simp)) trivial] at ra
    rw [operand_on_visit bounds (need := .full) reach right (ok _ (by simp)) trivial] at rb
    exact ⟨⟨f.eval x y,project mask s,mem⟩,by simp [runOp,ra,rb,bind,pure,Except.bind,Except.pure],rfl,rfl,project_twice ..⟩
  case select f dst a b yesArg noArg =>
    obtain ⟨x,left,more⟩ := Result.bind_ok run
    obtain ⟨y,right,more⟩ := Result.bind_ok more
    obtain ⟨v,picked,done⟩ := Result.bind_ok more
    cases done
    have eq : [(a,Need.full),(b,.full),(yesArg,.result dst),(noArg,.result dst)] = uses := by simpa [reads] using found
    subst uses
    have ra := project_read mask left
    have rb := project_read mask right
    rw [operand_on_visit bounds (need := .full) reach left (ok _ (by simp)) trivial] at ra
    rw [operand_on_visit bounds (need := .full) reach right (ok _ (by simp)) trivial] at rb
    let selected := if f.eval x y then yesArg else noArg
    have read : readArg s selected = .ok v := picked
    have valid := ok (selected, .result dst) (by dsimp [selected]; split <;> simp)
    have same := low_result (low_operand mask selected v)
      (fun wide => operand_on_visit bounds (need := .result dst) reach read valid wide)
    have final := project_read mask read
    refine ⟨⟨true,(project mask s).set! dst (some (.word (operand mask selected v))),mem⟩,
      ?_,rfl,rfl,updated _ _ _ same⟩
    dsimp only [selected] at final
    simp only [runOp,ra,rb,bind,pure,Except.bind,Except.pure,final,selected]
  case len dst src =>
    obtain ⟨n,read,done⟩ := Result.bind_ok run
    cases done
    exact ⟨⟨true,(project mask s).set! dst (some (.word n.toUInt64)),mem⟩,
      by simp [runOp,project_length mask read,bind,pure,Except.bind,Except.pure],rfl,rfl,updated _ _ _ rfl⟩
  case byteLoad dst src idx layout =>
    obtain ⟨v,get,more⟩ := Result.bind_ok run
    obtain ⟨off,read,done⟩ := Result.bind_ok more
    have eq : [(idx,Need.full)] = uses := by simpa [reads] using found
    subst uses
    have arg := project_read mask read
    rw [operand_on_visit bounds (need := .full) reach read (ok _ (by simp)) trivial] at arg
    dsimp only at done
    split at done <;> rename_i edge <;> cases done
    · exact ⟨⟨false,project mask s,mem⟩,
        by simp [runOp,project_view mask get,arg,edge,bind,pure,Except.bind,Except.pure],rfl,rfl,project_twice ..⟩
    · exact ⟨⟨true,(project mask s).set! dst (some (.word (v.wordAt mem off.toNat layout))),mem⟩,
        by simp [runOp,project_view mask get,arg,edge,bind,pure,Except.bind,Except.pure],rfl,rfl,updated _ _ _ rfl⟩
  case octetLoad dst src idx layout =>
    obtain ⟨view,get,more⟩ := Result.bind_ok run
    cases view <;> try cases more
    case slice cells first stop =>
      obtain ⟨off,read,done⟩ := Result.bind_ok more
      have eq : [(idx,Need.full)] = uses := by simpa [reads] using found
      subst uses
      have arg := project_read mask read
      rw [operand_on_visit bounds (need := .full) reach read (ok _ (by simp)) trivial] at arg
      have view := project_live mask get rfl
      dsimp only at done
      split at done <;> rename_i edge
      · cases done
        exact ⟨⟨false,project mask s,mem⟩,
          by simp [runOp,view,arg,edge,bind,pure,Except.bind,Except.pure],rfl,rfl,project_twice ..⟩
      · obtain ⟨skip,_,rest⟩ := Result.bind_ok done
        cases skip
        obtain ⟨word,loaded,final⟩ := Result.bind_ok rest
        cases final
        simp [bind,pure,Except.bind,Except.pure,throw,MonadExceptOf.throw] at loaded
        exact ⟨⟨true,(project mask s).set! dst (some (.word word)),mem⟩,
          by simp [runOp,view,arg,edge,loaded,bind,pure,Except.bind,Except.pure],rfl,rfl,updated _ _ _ rfl⟩
  case octetFind dst src j reverse =>
    obtain ⟨view,get,more⟩ := Result.bind_ok run
    cases view <;> try cases more
    case slice cells first stop =>
      obtain ⟨v,read,done⟩ := Result.bind_ok more
      cases v <;> try cases done
      case octet needle =>
        have view := project_live mask get rfl
        have byte := project_live mask read rfl
        cases hit : octetSearchIndex cells first stop needle reverse with
        | none =>
          simp [hit,pure,Except.pure] at done
          subst out
          exact ⟨⟨false,project mask s,mem⟩,
            by simp [runOp,view,byte,hit,bind,pure,Except.bind,Except.pure],rfl,rfl,project_twice ..⟩
        | some i =>
          simp [hit,pure,Except.pure] at done
          subst out
          exact ⟨⟨true,(project mask s).set! dst (some (.word i.toUInt64)),mem⟩,
            by simp [runOp,view,byte,hit,bind,pure,Except.bind,Except.pure],rfl,rfl,updated _ _ _ rfl⟩
  case byteStore src idx a layout =>
    obtain ⟨v,get,more⟩ := Result.bind_ok run
    obtain ⟨off,index,more⟩ := Result.bind_ok more
    obtain ⟨x,read,done⟩ := Result.bind_ok more
    have eq : [(idx,Need.full),(a,.full)] = uses := by simpa [reads] using found
    subst uses
    have ri := project_read mask index
    have ra := project_read mask read
    rw [operand_on_visit bounds (need := .full) reach index (ok _ (by simp)) trivial] at ri
    rw [operand_on_visit bounds (need := .full) reach read (ok _ (by simp)) trivial] at ra
    by_cases external : v.external
    case neg =>
      rw [RepeatedStores.refused_immutable get index read external] at run
      cases run
      exact ⟨_,RepeatedStores.refused_immutable (project_view mask get) ri ra external,rfl,rfl,project_twice ..⟩
    by_cases inside : off.toNat + layout.bytes ≤ v.length ∧ x ≤ layout.maxValue
    · rw [RepeatedStores.run_store_field get index read inside.1 inside.2 external] at run
      cases run
      exact ⟨_,RepeatedStores.run_store_field (project_view mask get) ri ra inside.1 inside.2 external,
        rfl,rfl,project_twice ..⟩
    · have bad : v.length < off.toNat + layout.bytes ∨ layout.maxValue < x := by
        by_cases room : off.toNat + layout.bytes ≤ v.length
        · exact Or.inr (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge fun fit =>
            inside ⟨room,UInt64.le_iff_toNat_le.mpr fit⟩))
        · exact Or.inl (Nat.lt_of_not_ge room)
      rw [FieldSlice.store_refusal get index read bad] at run
      cases run
      exact ⟨_,FieldSlice.store_refusal (project_view mask get) ri ra bad,rfl,rfl,project_twice ..⟩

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
  obtain ⟨wide,equal⟩ := c.privateLocals
  simp [narrow,equal,localMask,Array.getElem?_append_left,formal]

theorem Certificate.selected_word (c : Certificate p bounds) (chosen : i ∈ c.locals) :
    p.decl.args.length ≤ i ∧ (p.decl.locals[i-p.decl.args.length]?).any (·.ty == .word) = true := by
  obtain ⟨_,mark⟩ := List.mem_filter.mp chosen
  have outside : p.decl.args.length ≤ i := Nat.le_of_not_gt fun smaller => by
    rw [c.formal smaller] at mark
    contradiction
  obtain ⟨wide,equal⟩ := c.privateLocals
  refine ⟨outside,?_⟩
  have idx : (Array.replicate p.decl.args.length false).size ≤ i := by simpa using outside
  simp only [narrow,equal,localMask] at mark
  rw [Array.getElem?_append_right idx] at mark
  simp only [Array.size_replicate,Array.getElem?_mapIdx,List.getElem?_toArray] at mark
  cases hit : p.decl.locals[i-p.decl.args.length]? with
  | none => simp [hit] at mark
  | some slot =>
    rw [hit] at mark
    exact (Bool.and_eq_true_iff.mp mark).1

theorem Certificate.returned_arg (c : Certificate p bounds) (formal : i < p.decl.args.length) :
    (project c.mask s)[i]? = s[i]? := by
  simp only [project,Array.getElem?_mapIdx]
  cases s[i]? with
  | none => rfl
  | some val =>
    cases val with
    | none => rfl
    | some v => cases v <;> simp [projectCell,stored,c.formal formal]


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
