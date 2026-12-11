import Vive.Core.ReferenceFacts
import Vive.Core.Optimize.FixedGroups.Preflight
import Vive.Core.FixedGroupBounds
import Vive.Core.Range.Observations

namespace Vive.Core.FixedGroups.Preflight
open Reference

def Word.eval (start : Slots) : Word → Option UInt64
  | .literal w => some w
  | .input i => (readArg start (.reg i)).toOption
  | .length v => (readLength start v).toOption.map (·.toUInt64)
  | .shift a bits => (a.eval start).map fun x => (.shl : Bin).eval x bits
  | .quotient a d => (a.eval start).map fun x => x / d
  | .remainder a d => (a.eval start).map fun x => x % d

def Test.holds (start : Slots) (t : Test) : Prop :=
  let (cmp,a,b) := match t with
    | .equal a b => (IR.Cmp.eq,a,b)
    | .below a b => (IR.Cmp.lt,a,b)
    | .atMost a b => (IR.Cmp.le,a,b)
  ∃ x y, a.eval start = some x ∧ b.eval start = some y ∧ cmp.eval x y = true

def Cell.matches (c : Cell) (start s : Slots) (i : Nat) : Prop :=
  (c.original = true → s[i]? = start[i]?) ∧
  ∀ term, c.word = some term → (readArg s (.reg i)).toOption = term.eval start

structure Valid (start s : Slots) (env : Env) : Prop where
  size : s.size = env.cells.size
  cell : ∀ (i : Nat) (c : Cell), env.cells[i]? = some c → c.matches start s i
  tests : ∀ t ∈ env.tests, t.holds start

variable {start s t : Slots} {env next : Env} {term : Word}

private theorem read_set (present : i < s.size) :
    readArg (s.set! i (some (.word w))) (.reg i) = .ok w := by
  simp [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt present,
    bind,Except.bind,pure,Except.pure]

private theorem length_frame (same : s[i]? = t[i]?) : readLength s i = readLength t i := by
  simp [readLength,liveAt,same]

theorem Valid.arg (valid : Valid start s env) (known : env.arg a = some term) :
    (readArg s a).toOption = term.eval start := by
  cases a with
  | lit w => simp [Env.arg] at known; subst term; rfl
  | reg i =>
    cases atI : env.cells[i]? with
    | none => simp [Env.arg,atI] at known
    | some c => exact (valid.cell i c atI).2 term (by simpa [Env.arg,atI] using known)

theorem Valid.original (valid : Valid start s env) (old : env.original i = true) : s[i]? = start[i]? := by
  cases atI : env.cells[i]? with
  | none => simp [Env.original,atI] at old
  | some c => exact (valid.cell i c atI).1 (by simpa [Env.original,atI] using old)

theorem Valid.put (valid : Valid start s env) (recorded : ∀ term, chosen = some term → term.eval start = some w) :
    Valid start (s.set! dst (some (.word w))) (env.put dst chosen) := by
  refine ⟨by simpa [Env.put] using valid.size,?_,valid.tests⟩
  intro i c hit
  by_cases same : dst = i
  · subst i
    have inside : dst < env.cells.size := by
      have := (Array.getElem?_eq_some_iff.mp hit).1
      simpa [Env.put] using this
    have current : dst < s.size := valid.size ▸ inside
    rw [show (env.put dst chosen).cells[dst]? = some ⟨chosen,false⟩ from by
      simp [Env.put,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt inside]] at hit
    cases hit
    refine ⟨by simp,fun term known => ?_⟩
    rw [read_set current,recorded term known]
    rfl
  · have oldCell : env.cells[i]? = some c := by simpa [Env.put,Array.set!_eq_setIfInBounds,same] using hit
    have oldSlot := Range.set_other (s := s) dst (some (.word w)) i (by simpa using Ne.symm same)
    obtain ⟨original,word⟩ := valid.cell i c oldCell
    exact ⟨fun h => oldSlot.trans (original h),fun term known => by rw [readArg_reg_congr oldSlot]; exact word term known⟩

theorem Valid.test (valid : Valid start s env) (left : readArg s a = .ok x) (right : readArg s b = .ok y)
    (yes : cmp.eval x y = true) : Valid start s (env.test cmp a b) := by
  unfold Env.test
  cases ax : env.arg a with
  | none => exact valid
  | some u =>
    cases bx : env.arg b with
    | none => exact valid
    | some v =>
      refine ⟨valid.size,valid.cell,?_⟩
      intro t member
      rcases List.mem_cons.mp member with rfl | old
      · have xval := valid.arg ax
        have yval := valid.arg bx
        rw [left] at xval
        rw [right] at yval
        cases cmp <;> exact ⟨x,y,xval.symm,yval.symm,yes⟩
      · exact valid.tests t old

theorem initial_valid (size : start.size = n) : Valid start start (initial n) := by
  refine ⟨by simpa [initial] using size,?_,by simp [initial]⟩
  intro i c hit
  have present : i < n := by
    have := (Array.getElem?_eq_some_iff.mp hit).1
    simpa [initial] using this
  have atI : (initial n).cells[i]? = some ⟨some (.input i),true⟩ := by
    simp [initial,Array.getElem?_range,present]
  rw [atI] at hit
  cases hit
  refine ⟨fun _ => rfl,?_⟩
  intro term same
  cases same
  rfl

private theorem Valid.map_arg (valid : Valid start s env) (read : readArg s a = .ok w)
    (f : Word → Word) (g : UInt64 → UInt64) (eval : ∀ term, (f term).eval start = (term.eval start).map g)
    (known : (env.arg a).map f = some term) : term.eval start = some (g w) := by
  cases atArg : env.arg a with
  | none => simp [atArg] at known
  | some origin =>
    have same : f origin = term := by simpa [atArg] using known
    rw [← same,eval,← valid.arg atArg,read]
    rfl

theorem advance_run (valid : Valid start s env) (accepted : advance? env op observed = some next)
    (raw : runOp policy s mem op = .ok out) (learned : observed = true → out.ok = true) :
    Valid start out.slots next := by
  cases op <;> try (simp [advance?] at accepted)
  case set d a =>
    subst next
    obtain ⟨w,read,done⟩ := Result.bind_ok raw
    cases done
    apply valid.put
    intro term atArg
    rw [← valid.arg atArg,read]
    rfl
  case len d view =>
    subst next
    obtain ⟨n,read,done⟩ := Result.bind_ok raw
    cases done
    apply valid.put
    intro term known
    by_cases orig : env.original view = true
    · simp [orig] at known
      subst term
      have measured : readLength start view = .ok n := (length_frame (valid.original orig)).symm.trans read
      simp [Word.eval,measured,Except.toOption]
    · simp [orig] at known
  case cmp cmp a b =>
    subst next
    obtain ⟨same,x,y,left,right,truth⟩ := Range.cmp_values raw
    rw [same]
    split
    · rename_i observed
      exact valid.test left right (truth.symm.trans (learned observed))
    · exact valid
  case bin fn d a b =>
    cases fn <;> try (simp [advance?] at accepted)
    case shl =>
      cases b <;> try (simp [advance?] at accepted)
      case lit bits =>
        by_cases bounded : bits < 64
        · simp [advance?,bounded] at accepted
          subst next
          obtain ⟨w,read,more⟩ := Result.bind_ok raw
          have literal : readArg s (.lit bits) = .ok bits := rfl
          simp [literal,bind,Except.bind,pure,Except.pure] at more
          cases more
          apply valid.put
          intro term known
          exact valid.map_arg read _ _ (fun _ => rfl) known
        · simp [advance?,bounded] at accepted
  case divmod q r a b =>
    cases b <;> try (simp [advance?] at accepted)
    case lit divisor =>
      by_cases zero : divisor = 0
      · simp [advance?,zero] at accepted
      · simp [advance?,zero] at accepted
        subst next
        obtain ⟨w,read,more⟩ := Result.bind_ok raw
        have literal : readArg s (.lit divisor) = .ok divisor := rfl
        simp [literal,zero,bind,Except.bind,pure,Except.pure] at more
        cases more
        apply Valid.put
        · apply valid.put
          intro term known
          exact valid.map_arg read _ _ (fun _ => rfl) known
        · intro term known
          exact valid.map_arg read _ _ (fun _ => rfl) known

private theorem source_present (raw : Reference.RawStep proc policy pc s dst t) : pc < proc.code.size := by
  cases raw with
  | jump hit | op hit _ | scheduled hit _ | denied hit _ | windowRefused hit | call hit _ _ => exact (Array.getElem?_eq_some_iff.mp hit).1

theorem ordered_hit (boundary : ordered proc head finish = true) (raw : Reference.RawStep proc policy pc s dst t) :
    orderedEdge head finish pc dst = true := by
  obtain ⟨ok,member,_⟩ := raw_edge raw
  have pcValid := List.all_eq_true.mp boundary pc (List.mem_range.mpr (source_present raw))
  exact List.all_eq_true.mp pcValid (dst,ok) member

theorem next_valid (valid : Valid start s env) (accepted : next? proc pc env = some next)
    (raw : Reference.RawStep proc policy pc s dst t) (forward : dst = pc+1) : Valid start t next := by
  cases raw with
  | jump hit =>
    simp [next?,hit,forward] at accepted
    subst next
    exact valid
  | scheduled hit why | denied hit why => cases why <;> simp [next?,hit,advance?] at accepted
  | windowRefused hit => simp [next?,hit,advance?] at accepted
  | call hit _ _ => simp [next?,hit,advance?] at accepted
  | @op m op out yes no hit executed =>
    by_cases yesPC : yes = pc+1
    · have accepted' : advance? env op (yes != no) = some next := by simpa [next?,hit,yesPC] using accepted
      apply advance_run valid accepted' executed
      intro observed
      cases h : out.ok
      · simp [h] at forward
        simp [yesPC,forward] at observed
      · rfl
    · simp [next?,hit,yesPC] at accepted

private theorem next_env (known : run? proc (pc+1) = some result) :
    ∃ env, run? proc pc = some env ∧ next? proc pc env = some result := by
  cases prior : run? proc pc with
  | none => simp [run?,prior,bind,Option.bind] at known
  | some env => exact ⟨env,rfl,by simpa [run?,prior,bind,Option.bind] using known⟩

theorem prefix_valid (boundary : ordered proc head finish = true) (shape : start.size = proc.decl.slots.length)
    (visit : Analysis.Visit (Reference.RawStep proc policy) start pc s) (before : pc < head)
    (envAt : run? proc pc = some env) : Valid start s env := by
  induction visit generalizing env with
  | entry =>
    simp [run?] at envAt
    subst env
    exact initial_valid shape
  | @next pc s dst t prior raw ih =>
    have order := ordered_hit boundary raw
    simp [orderedEdge,before] at order
    obtain ⟨beforeSrc,rfl⟩ := order
    obtain ⟨old,atOld,updated⟩ := next_env envAt
    exact next_valid (ih beforeSrc atOld) updated raw rfl

/-- A reachable body point has one real entry from the checked prefix. Later
    iterations reuse the same entry, and outside edges cannot create one. -/
theorem entered_from_prefix (boundary : ordered proc head finish = true)
    (nonempty : 0 < head ∧ head < finish) (shape : start.size = proc.decl.slots.length)
    (computed : run? proc head = some env) (visit : Analysis.Visit (Reference.RawStep proc policy) start pc s)
    (region : pc = head ∨ head < pc ∧ pc < finish) :
    ∃ entry, Valid start entry env ∧ Walk proc policy head finish entry pc s := by
  induction visit with
  | entry => rcases region with same | interior <;> omega
  | @next pc s dst t prior raw ih =>
    have edge := ordered_hit boundary raw
    by_cases pre : pc < head
    · rcases region with atHead | ⟨lower,upper⟩
      · subst dst
        have advance : pc+1 = head := by simpa [orderedEdge,pre,Nat.not_lt_of_ge (Nat.le_of_lt pre)] using edge
        have computed' : run? proc (pc+1) = some env := advance ▸ computed
        obtain ⟨before,atOld,updated⟩ := next_env computed'
        exact ⟨t,next_valid (prefix_valid boundary shape prior pre atOld) updated raw advance.symm,.start⟩
      · simp [orderedEdge,inside,lower,upper,Nat.ne_of_gt lower,Nat.not_lt_of_ge (Nat.le_of_lt lower),
          Nat.not_le_of_gt pre] at edge
    · by_cases before : pc < finish
      · have src : pc = head ∨ head < pc ∧ pc < finish := by omega
        obtain ⟨entry,valid,previous⟩ := ih src
        exact ⟨entry,valid,.next previous raw region⟩
      · rcases region with same | ⟨lower,upper⟩
        · simp [orderedEdge,same,pre,before] at edge
        · simp [orderedEdge,inside,lower,upper,Nat.ne_of_gt lower,Nat.not_lt_of_ge (Nat.le_of_lt lower),before] at edge

private theorem extent_sound (length : (Word.length view).eval start = some word) :
    word.toNat ≤ Range.extent start view := by
  cases raw : readLength start view with
  | error _ => simp [Word.eval,raw,Except.toOption] at length
  | ok n =>
    have same : n.toUInt64 = word := by simpa [Word.eval,raw,Except.toOption] using length
    exact same ▸ Range.measured_le raw

private theorem atMost_sound (held : (Test.atMost a b).holds start) :
    ∃ x y, a.eval start = some x ∧ b.eval start = some y ∧ x.toNat ≤ y.toNat := by
  obtain ⟨x,y,left,right,le⟩ := held
  exact ⟨x,y,left,right,by simpa [IR.Cmp.eval,UInt64.le_iff_toNat_le] using le⟩

private theorem equal_sound (held : (Test.equal a b).holds start) :
    ∃ x, a.eval start = some x ∧ b.eval start = some x := by
  obtain ⟨x,y,left,right,eq⟩ := held
  have same : x = y := by simpa [IR.Cmp.eval] using eq
  exact ⟨x,left,same ▸ right⟩

variable {tests : List Test} {count stop scaled : Word} {stride : Nat}

private theorem cap_sound (truth : ∀ test ∈ tests, Test.holds start test)
    (hit : tests.any (capFits count stride) = true) :
    ∃ x, count.eval start = some x ∧ x.toNat * stride < 2^64 := by
  obtain ⟨t,member,fit⟩ := List.any_eq_true.mp hit
  cases t <;> try (simp [capFits] at fit)
  case atMost a b =>
    cases b <;> try (simp [capFits] at fit)
    case literal cap =>
      obtain ⟨same,bound⟩ := fit
      subst a
      obtain ⟨x,y,left,right,le⟩ := atMost_sound (truth _ member)
      have capEq : cap = y := by simpa [Word.eval] using right
      subst y
      exact ⟨x,left,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le) bound⟩

theorem product_sound (truth : ∀ test ∈ tests, Test.holds start test)
    (hit : product tests count stride scaled = true) :
    ∃ x, count.eval start = some x ∧ scaled.eval start = some (UInt64.ofNat (x.toNat*stride)) ∧
      x.toNat * stride < 2^64 := by
  cases scaled <;> try (simp [product] at hit)
  case shift a bits =>
    obtain ⟨⟨⟨same,small⟩,factor⟩,bound⟩ := hit
    subst a
    obtain ⟨x,left,fit⟩ := cap_sound truth (List.any_eq_true.mpr bound)
    have value : (.shl : Bin).eval x bits = UInt64.ofNat (x.toNat*stride) := by
      apply UInt64.toNat_inj.mp
      rw [IR.Bin.eval,← UInt64.shiftLeft_eq_shiftLeft_mod,UInt64.toNat_shiftLeft,Nat.mod_eq_of_lt small,
        Nat.shiftLeft_eq,factor,Nat.mod_eq_of_lt fit,UInt64.toNat_ofNat_of_lt' fit]
    exact ⟨x,left,by simp [Word.eval,left,value],fit⟩

private theorem whole_sound (truth : ∀ test ∈ tests, Test.holds start test) (hit : whole tests stop stride = true) :
    ∃ x, (Word.quotient stop (UInt64.ofNat stride)).eval start = some x ∧
      stop.eval start = some (UInt64.ofNat (x.toNat*stride)) ∧ x.toNat*stride < 2^64 := by
  obtain ⟨_,fits,present⟩ := (show 0 < stride ∧ stride < 2^64 ∧ _ from by simpa [whole,and_assoc] using hit)
  obtain ⟨r,remainder,zero⟩ := equal_sound (truth _ present)
  have zeroR : r = 0 := by simpa [Word.eval] using zero.symm
  subst r
  cases limit : stop.eval start with
  | none => simp [Word.eval,limit] at remainder
  | some w =>
    have rem : w % UInt64.ofNat stride = 0 := by simpa [Word.eval,limit] using remainder
    have natRem := congrArg UInt64.toNat rem
    simp [UInt64.toNat_ofNat_of_lt' fits] at natRem
    have total : (w / UInt64.ofNat stride).toNat * stride = w.toNat := by
      rw [UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' fits]
      have full := Nat.mod_add_div w.toNat stride
      simpa [natRem,Nat.mul_comm] using full
    refine ⟨w / UInt64.ofNat stride,by simp [Word.eval,limit],?_,?_⟩
    · rw [total,UInt64.ofNat_toNat]
    · rw [total]
      exact w.toNat_lt

theorem count_sound (truth : ∀ test ∈ tests, Test.holds start test) (found : count? tests stop stride = some count) :
    ∃ x, count.eval start = some x ∧ stop.eval start = some (UInt64.ofNat (x.toNat*stride)) ∧
      x.toNat * stride < 2^64 := by
  unfold count? at found
  split at found
  · split at found
    · rename_i hit
      cases found
      exact product_sound truth hit
    · cases found
  · split at found
    · rename_i hit
      cases found
      exact whole_sound truth hit
    · cases found

theorem storage_sound (truth : ∀ test ∈ tests, Test.holds start test) (countAt : count.eval start = some n)
    (stopAt : stop.eval start = some (UInt64.ofNat (n.toNat*controlStride)))
    (controlFits : n.toNat*controlStride < 2^64) (hit : storageFits tests stop count controlStride view stride = true) :
    n.toNat*stride < 2^64 ∧ n.toNat*stride ≤ Range.extent start view := by
  rcases Bool.or_eq_true_iff.mp hit with simple | scaled
  · rcases Bool.or_eq_true_iff.mp simple with shared | divided
    · obtain ⟨length,same⟩ := Bool.and_eq_true_iff.mp shared
      have sameStop : stop = .length view := beq_iff_eq.mp length
      have sameStride : stride = controlStride := beq_iff_eq.mp same
      subst stop stride
      exact ⟨controlFits,by simpa only [UInt64.toNat_ofNat_of_lt' controlFits] using extent_sound stopAt⟩
    · obtain ⟨sizes,member⟩ := Bool.and_eq_true_iff.mp divided
      have fit : stride < 2^64 := of_decide_eq_true (Bool.and_eq_true_iff.mp sizes).2
      obtain ⟨x,y,left,right,le⟩ := atMost_sound (truth _ (List.contains_iff_mem.mp member))
      rw [countAt] at left
      cases left
      change ((Word.length view).eval start).map (fun x => x / UInt64.ofNat stride) = some y at right
      cases len : (Word.length view).eval start with
      | none => simp [len] at right
      | some room =>
        rw [len] at right
        have quotient : room / UInt64.ofNat stride = y := Option.some.inj right
        rw [← quotient,UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' fit] at le
        have enough := quotient_extent n.toNat stride room.toNat le
        exact ⟨Nat.lt_of_le_of_lt enough room.toNat_lt,Nat.le_trans enough (extent_sound len)⟩
  · obtain ⟨t,member,hit⟩ := List.any_eq_true.mp scaled
    cases t <;> try (simp [measuredProduct] at hit)
    case atMost a b =>
      cases b <;> try (simp [measuredProduct] at hit)
      case length v =>
        obtain ⟨same,productHit⟩ := hit
        subst v
        obtain ⟨x,left,scaledAt,fit⟩ := product_sound truth productHit
        rw [countAt] at left
        cases left
        obtain ⟨word,room,actual,measured,le⟩ := atMost_sound (truth _ member)
        rw [scaledAt] at actual
        cases actual
        rw [UInt64.toNat_ofNat_of_lt' fit] at le
        exact ⟨fit,Nat.le_trans le (extent_sound measured)⟩

private theorem Valid.read (valid : Valid start s env) (known : env.arg a = some expression)
    (value : expression.eval start = some w) : readArg s a = .ok w := by
  have same := (valid.arg known).trans value
  cases raw : readArg s a with
  | error _ => simp [raw,Except.toOption] at same
  | ok found => congr; simpa [raw,Except.toOption] using same

/-- Every accepted byte field is within the actual view on any Reference
    history from a normal frame. The source's own preflight supplies the
    complete-group and no-wrap facts. -/
theorem Field.bound_on_visit {view index : Nat} (field : Field proc) (shape : start.size = proc.decl.slots.length)
    (trace : Analysis.Visit (RawStep proc policy) start pc s) (selected : field.admits pc view index width = true)
    (read : readArg s (.reg index) = .ok word) : word.toNat + width ≤ Range.extent s view := by
  obtain ⟨before,offset⟩ := Bool.and_eq_true_iff.mp selected
  obtain ⟨roles,interior⟩ := Bool.and_eq_true_iff.mp before
  obtain ⟨v,i⟩ := Bool.and_eq_true_iff.mp roles
  have sameView : view = field.view := beq_iff_eq.mp v
  have sameIndex : index = field.index := beq_iff_eq.mp i
  subst view index
  obtain ⟨lower,upper⟩ := (show field.head < pc ∧ pc < field.finish from by simpa [inside] using interior)
  let loop : FieldLoop proc field.head field.finish field.control field.stop field.index field.view :=
    ⟨field.setup.source,field.setup.room.2,field.setup.counter,field.address,field.setup.stopFrame,field.viewFrame⟩
  obtain ⟨entry,valid,walk⟩ := entered_from_prefix field.setup.ordered
    ⟨field.setup.room.1,Nat.lt_trans (Nat.lt_succ_self _) field.setup.room.2⟩ shape field.setup.computed
    trace (Or.inr ⟨lower,upper⟩)
  obtain ⟨n,countAt,stopAt,controlFits⟩ := count_sound valid.tests field.setup.resolved
  obtain ⟨addressFits,storage⟩ := storage_sound valid.tests countAt stopAt controlFits field.room
  have framed := Range.extent_eq (valid.original field.original)
  have initial : loop.Facts n.toNat 0 field.head entry := by
    refine ⟨Nat.zero_le _,fun atHead => False.elim (atHead rfl),valid.read field.setup.limitAt stopAt,?_,?_,?_⟩
    · rw [framed]
      exact storage
    · refine ⟨0,by simp,?_⟩
      simpa using valid.read field.setup.zero (show (Word.literal 0).eval start = some 0 from rfl)
    · refine ⟨0,by simp,?_⟩
      simpa using valid.read field.zero (show (Word.literal 0).eval start = some 0 from rfl)
  cases ph : (field.address.phases[pc]?).join with
  | none => rw [ph] at offset; cases offset
  | some phase =>
    rw [ph] at offset
    exact loop.in_bounds initial controlFits addressFits walk (Nat.ne_of_gt lower) ph (of_decide_eq_true offset) read

theorem Field.reference_bound {view index : Nat} (field : Field proc) (shape : start.size = proc.decl.slots.length)
    (trace : History prog policy proc start pc s) (selected : field.admits pc view index width = true)
    (read : readArg s (.reg index) = .ok word) : word.toNat + width ≤ Range.extent s view :=
  field.bound_on_visit shape trace.toRaw selected read

/-- The native worker's incoming-arity gate supplies the normal frame size.
    On a live byte view, its extent is precisely the descriptor length. -/
theorem Field.byte_fits {view index : Nat} {initial : Memory} (field : Field proc)
    (reach : Reachable prog policy root args initial proc pc s)
    (rootMember : root ∈ prog.procs) (rootShape : args.size = root.decl.args.length)
    (arity : incomingArity prog proc = true) (selected : field.admits pc view index width = true)
    (descriptor : liveAt s view = .ok (.byteView bytes)) (read : readArg s (.reg index) = .ok word) :
    word.toNat + width ≤ bytes.length := by
  obtain ⟨start,trace⟩ := reach.history
  have shape := trace.frame_size.symm.trans (reach.frame_size rootMember rootShape arity)
  simpa [Range.extent,OwnerHeaders.header,OwnerHeaders.tag,descriptor,Except.toOption] using
    field.reference_bound shape trace selected read

end Vive.Core.FixedGroups.Preflight
