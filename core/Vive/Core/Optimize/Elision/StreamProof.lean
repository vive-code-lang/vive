-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Stream.Certificate
import Vive.Core.Optimize.Loops.IterationProof
import Vive.Core.Optimize.Elision.Walk

namespace Vive.Core.Optimizer.Elision.Stream
open Reference Loops

def Equation.holds (eq : Equation) (s init : Values) (lap : Nat) :=
  eq.now.eval s % 2^64 = (eq.initial.eval init + eq.stride * lap) % 2^64

theorem equation_holds : (equation a b k).holds s t j ↔
    a.eval s % 2^64 = (b.eval t + k*j) % 2^64 := by
  unfold Equation.holds equation Form.eval
  dsimp only
  omega

private theorem known_terms (guarded : ∀ i w, given.lookup i = some w → init (.word i) = (w.toNat : Int))
    (hit : known? given terms = some n) : terms.eval init = n := by
  induction terms generalizing n with
  | nil => cases hit; rfl
  | cons pair more ih =>
    obtain ⟨x,k⟩ := pair
    cases x <;> try contradiction
    rename_i i
    obtain ⟨v,word,there⟩ := Option.bind_eq_some.mp hit
    obtain ⟨d,read,done⟩ := Option.bind_eq_some.mp there
    cases done
    simp only [Terms.eval,guarded _ _ word,ih read]

theorem Equation.entry (guarded : ∀ i w, given.lookup i = some w → init (.word i) = (w.toNat : Int))
    (hit : g.enters given) : Equation.holds g init init 0 := by
  let diff := g.now.plus g.initial (-1)
  change (known? given diff.terms).any _ = true at hit
  cases got : known? given diff.terms with
  | none => simp [got] at hit
  | some n =>
    have modEq : diff.eval init % 2^64 = 0 := by
      simp only [got,Option.any_some,beq_iff_eq] at hit
      rw [Form.eval,known_terms guarded got]; exact hit
    simp only [diff,Form.eval_plus] at modEq
    unfold holds; omega

private theorem result_mod (raw : runOp policy s m op = .ok out) (shape : slots ≤ s.size)
    (assigned_ : result? slots op = some (d,f)) :
    values out.slots (.word d) % 2^64 = f.eval (values s) % 2^64 := by
  unfold result? at assigned_
  split at assigned_
  · split at assigned_ <;> try contradiction
    obtain ⟨a,read,done⟩ := Result.bind_ok raw
    cases done; cases assigned_
    rw [assigned (by omega),operand read]
  · rename_i fn dst x y
    obtain ⟨a,left,more⟩ := Result.bind_ok raw
    obtain ⟨b,right,done⟩ := Result.bind_ok more
    cases done
    obtain ⟨_,h,hit⟩ := Option.bind_eq_some.mp assigned_
    have size : dst < s.size := by simp [guard] at h; omega
    have got := assigned size (fn.eval a b)
    have l := operand left
    have r := operand right
    cases fn <;> try contradiction
    case add =>
      cases hit
      rw [got,Form.eval_plus,l,r]
      simp [IR.Bin.eval,UInt64.toNat_add]
    case sub =>
      cases hit
      rw [got,Form.eval_plus,l,r]
      simp only [IR.Bin.eval,UInt64.toNat_sub]
      have := b.toNat_lt; omega
    case mul =>
      dsimp only at hit
      split at hit <;> try contradiction
      all_goals
        cases hit
        first | cases left | cases right
        rw [got]
        simp [l,r,IR.Bin.eval,UInt64.toNat_mul,Int.ofNat_emod,Int.mul_comm]
    case shl =>
      cases y <;> try contradiction
      cases hit; cases right
      rw [got]
      simp [l,IR.Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_mod,Nat.mod_mod,Nat.shiftLeft_eq,Int.ofNat_emod,Int.mul_comm]
  · contradiction


def Arc.applies (e : Arc) (s t : Values) :=
  (∀ ds, e.changes = some ds → ∀ x : Variable, x.slot ∉ ds → t x = s x) ∧
  (∀ d f, e.assign = some (d,f) → t (.word d) % 2^64 = f.eval s % 2^64)

theorem stepped {b : Bool} :
    (if b then yes else no, Arc.ofOp n op b inputs) ∈ arcs n (.step op yes no) inputs := by
  cases b <;> simp [arcs]

theorem projected (step : RawStep p policy pc s dst t) (shape : p.decl.slots.length ≤ s.size) :
    s.size = t.size ∧ ∃ ins e, p.code[pc]? = some ins ∧ (dst,e) ∈ arcs p.decl.slots.length ins .opaque ∧
      e.applies (values s) (values t) := by
  cases step with
  | jump atPC => exact ⟨rfl,_,_,atPC,List.mem_cons_self,fun _ _ _ _ => rfl,by simp⟩
  | op atPC raw =>
    exact ⟨(Reference.run_size raw).symm,_,_,atPC,stepped,(Edge.op (inputs := .opaque) raw shape).1,
      fun _ _ hit => result_mod raw shape hit⟩
  | denied atPC why =>
    exact ⟨rfl,_,_,atPC,stepped (b := false),fun _ _ _ _ => rfl,by cases why <;> simp [Arc.ofOp,result?]⟩
  | scheduled atPC event =>
    exact ⟨event.size.symm,_,_,atPC,stepped,(Edge.scheduled (len := p.decl.slots.length) (inputs := .opaque) event).1,
      by cases event <;> simp [Arc.ofOp,result?]⟩
  | windowRefused atPC =>
    exact ⟨rfl,_,_,atPC,stepped (b := false),fun _ _ _ _ => rfl,by simp [Arc.ofOp,result?]⟩
  | call atPC ok ret =>
    exact ⟨by simp [moveArgs_size,restoreArgs_size],_,_,atPC,stepped,(opaque_call (len := p.decl.slots.length)).1,by simp [Arc.ofOp,result?]⟩

theorem Equation.advance (real : Arc.applies arc s t) (check : g.before? arc back = some prior)
    (known : Equation.holds prior s init j) : Equation.holds g t init (if back then j+1 else j) := by
  let base := if back then g.initial.plus (.literal g.stride) else g.initial
  have focus : base.eval init + g.stride * (j : Int) =
      g.initial.eval init + g.stride * (↑(if back then j+1 else j) : Int) := by
    cases back <;> simp [base,Int.mul_add]; omega
  unfold before? at check
  obtain ⟨diff,writes_ ,more⟩ := Option.bind_eq_some.mp check
  change (if g.now.untouched diff then some (if back then equation g.now base g.stride else g) else _) = some prior at more
  split at more
  · rename_i unchanged
    cases more
    rw [holds,Form.frame (real.1 _ writes_) unchanged]
    by_cases looped : back
    · simp only [looped,↓reduceIte] at known
      rw [← focus]
      exact equation_holds.mp known
    · simpa [holds,looped] using known
  · obtain ⟨_,_,changed⟩ := Option.bind_eq_some.mp more
    obtain ⟨⟨d,f⟩,assigned_,later⟩ := Option.bind_eq_some.mp changed
    dsimp only at later
    obtain ⟨_,rest,done⟩ := Option.bind_eq_some.mp later
    let k := g.now.coeff (.word d)
    let remain := g.now.plus (.term (.word d)) (-k)
    have holds_ : remain.untouched diff := by simpa [guard,k,remain] using rest
    have prior_ : equation (remain.plus f k) base g.stride = prior := Option.some.inj done
    rw [← prior_,equation_holds,Form.eval_plus,← Form.frame (real.1 _ writes_) holds_,focus] at known
    have scaled : (k*t (.word d)) % 2^64 = (k*f.eval s) % 2^64 := by
      rw [Int.mul_emod k (t _),Int.mul_emod k (f.eval s),real.2 _ _ assigned_]
    simp only [remain,Form.eval_plus,Form.eval_term,Int.neg_mul] at known
    unfold holds
    omega


/-- The physical edge still comes from the original control flow. Only a
    returning call can need stronger frame evidence than a raw step. -/
structure Step (inputs : Frames) (p : CheckedProc) (policy : RunPolicy) (pc : Nat) (s : Slots)
    (dst : Nat) (t : Slots) : Prop where
  raw : RawStep p policy pc s dst t
  applies : p.decl.slots.length ≤ s.size →
    ∃ ins e, p.code[pc]? = some ins ∧ (dst,e) ∈ arcs p.decl.slots.length ins inputs ∧
      e.applies (values s) (values t)

theorem Step.unrestricted (step : RawStep p policy pc s dst t) : Step .opaque p policy pc s dst t :=
  ⟨step,fun shape => (projected step shape).2⟩

abbrev Relation := Nat → Slots → Nat → Slots → Prop
inductive Segment (exec : Relation) (members : PCs) (head : Nat) (init : Slots) :
    Nat → Nat → Slots → Prop where
  | enter : Segment exec members head init 0 head init
  | edge (prior : Segment exec members head init j pc s) (here : members.contains pc) (there : members.contains dst)
      (step : exec pc s dst t) :
      Segment exec members head init (if dst == head then j+1 else j) dst t

abbrev Path inputs p policy := Segment (Step inputs p policy)

theorem Segment.map (path : Segment exec members head init j pc s)
    (trace : ∀ {i a j b}, exec i a j b → next i a j b) :
    Segment next members head init j pc s := by
  induction path with
  | enter => exact .enter
  | edge _ here there edge ih => exact .edge ih here there (trace edge)

private theorem target_accepted (edge : RawStep p policy pc s dst t) (accept : Nat → Bool)
    (all : ∀ ins, p.code[pc]? = some ins → allTargets accept ins) : accept dst := by
  cases edge with
  | jump site => exact all _ site
  | windowRefused site | denied site _ => exact (Bool.and_eq_true_iff.mp (all _ site)).2
  | op site _ | scheduled site _ | call site _ _ =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp (all _ site)
    split <;> assumption

theorem external (single : singleEntry p head members) (edge : RawStep p policy pc s dst t)
    (outside : members.contains pc = false) (inside : members.contains dst) : dst = head := by
  have all := (Bool.and_eq_true_iff.mp single).2
  have lands := target_accepted edge (fun dst => !members.contains dst || dst == head) fun ins hit => by
    have local_ := List.all_eq_true.mp all (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit))
    simpa [outside] using local_
  simpa [inside] using lands

def Guarded (given : Guards) (slots : Slots) :=
  ∀ i w, given.lookup i = some w → readArg slots (.reg i) = .ok w

private def Guards.Fixed (given : Guards) (s : Slots) :=
  ∀ i v, given.lookup i = some v → values s (.word i) = (v.toNat : Int)

private theorem Guards.agrees (ok : fixed.Fixed s) (read : readArg s arg = .ok a)
    (known : Guards.value fixed arg = some b) : a = b := by
  cases arg with
  | lit n => cases read; cases known; rfl
  | reg i =>
    apply UInt64.toNat_inj.mp
    exact (Range.seen read).symm.trans (Int.ofNat_inj.mp (ok i b known))

private theorem Guards.destination_eq (ok : fixed.Fixed s) (step : RawStep p policy pc s dst t)
    (site : p.code[pc]? = some ins) (known : Guards.destination fixed ins = some predicted) :
    dst = predicted := by
  unfold destination at known
  split at known <;> try contradiction
  obtain ⟨a,left,rest⟩ := Option.bind_eq_some.mp known
  obtain ⟨b,right,done⟩ := Option.bind_eq_some.mp rest
  cases step with
  | scheduled code why | denied code why => rw [site] at code; cases code; cases why
  | jump code | windowRefused code | call code _ _ => rw [site] at code; cases code
  | op code run =>
    rw [site] at code
    cases code
    obtain ⟨_,x,y,hx,hy,test⟩ := Range.cmp_values run
    rw [test,Guards.agrees ok hx left,Guards.agrees ok hy right]
    exact Option.some.inj done

private theorem admitted_arc (step : RawStep p policy pc s dst t) (site : p.code[pc]? = some ins)
    (hit : (dst,e) ∈ arcs len ins inputs) (guarded : Guards.Fixed given s) :
    (dst,e) ∈ guardedArcs len ins given inputs := by
  unfold guardedArcs; dsimp only; split
  · exact hit
  cases found : given.destination ins with
  | none => exact hit
  | some target => exact List.mem_filter.mpr ⟨hit,beq_iff_eq.mpr (Guards.destination_eq guarded step site found)⟩

def Trace.observes (c : Trace p head members given views inputs) (init : Slots) (j pc : Nat) (s : Slots) :=
  (∀ v ∈ views, extent s v = extent init v) ∧
    ∀ g ∈ c.rows.getD pc [], g.holds (values s) (values init) j

theorem Trace.facts (c : Trace p head members given views inputs) (shape : p.decl.slots.length ≤ init.size)
    (passed : Guarded given init) (path : Path inputs p policy members head init j pc s) :
    c.observes init j pc s := by
  obtain ⟨start,checked⟩ := Bool.and_eq_true_iff.mp c.checked
  let fixed := if c.narrow then given else []
  let kept := fixed.map (·.1) ++ views
  have arrived : given.Fixed init := fun i w found => congrArg Int.ofNat (Range.seen (passed i w found))
  suffices p.decl.slots.length ≤ s.size ∧ fixed.Fixed s ∧ c.observes init j pc s from this.2.2
  induction path with
  | enter =>
    refine ⟨shape,?_,fun _ _ => rfl,fun g member => g.entry arrived (List.all_eq_true.mp start _ member)⟩
    unfold fixed
    split
    · exact arrived
    · simp [Guards.Fixed]
  | @edge j pc s dst t _ here there step prior =>
    obtain ⟨ins,e,access,edge,actual⟩ := step.applies prior.1
    have size := Elision.same_size step.raw
    have list := List.all_eq_true.mp checked pc (by simpa using here)
    simp only [access,Option.any_some] at list
    have ok := List.all_eq_true.mp list (dst,e) (admitted_arc step.raw access edge prior.2.1)
    simp only [there,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
    have held (v : Variable) (member : v.slot ∈ kept) : values t v = values s v := by
      cases writes_ : e.changes with
      | none => simp [writes_] at ok
      | some ds =>
        simp only [writes_,Option.any_some] at ok
        have away : v.slot ∉ ds := by
          intro changed
          have absent := List.all_eq_true.mp ok.1 v.slot changed
          change (!(Std.HashSet.ofList kept).contains v.slot) = true at absent
          simp [member] at absent
        exact actual.1 ds writes_ v away
    refine ⟨size ▸ prior.1,?_,?_,?_⟩
    · intro i x found
      have member : i ∈ kept := by
        obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp found
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(i,x),by simp [eq],rfl⟩)
      exact (held (.word i) member).trans (prior.2.1 _ _ found)
    · intro v member
      have inside : v ∈ kept := List.mem_append_right _ member
      exact (Int.ofNat_inj.mp (held (.size v) inside)).trans (prior.2.2.1 v member)
    · intro g member
      have origin := List.all_eq_true.mp ok.2 g member
      cases checked : g.before? e (dst == head) with
      | none => simp [checked] at origin
      | some before =>
        have h : before ∈ c.rows.getD pc [] := by simpa [checked,List.contains_iff_mem] using origin
        exact Equation.advance actual checked (prior.2.2.2 _ h)


private theorem test_active (test : Test p t) (step : RawStep p policy pc s dst y)
    (site : pc = t.test) (inside : dst ≠ t.exit) :
    dst = t.body ∧ ∃ a b, readArg s test.left = .ok a ∧ readArg s test.right = .ok b ∧
      t.relation.holds a.toNat b.toNat := by
  cases step with
  | scheduled code why | denied code why => rw [site,test.site] at code; cases code; cases why
  | jump code | windowRefused code | call code _ _ => rw [site,test.site] at code; cases code
  | op code raw =>
    rw [site,test.site] at code
    cases code
    obtain ⟨_,a,b,left_,right_,result⟩ := Range.cmp_values raw
    have targets := test.targets
    have active_ : test.cmp.eval a b = test.taken := by
      rw [result] at inside
      cases side : test.taken <;> cases took : test.cmp.eval a b <;> simp_all
    have h := test.cmp.edge_sound a b
    rw [active_] at h
    constructor
    · rw [result,active_]
      cases side : test.taken <;> simp_all
    rw [← test.relation]
    cases side : test.flip <;> simp only [Test.left,Test.right,side,Bool.false_eq_true,↓reduceIte]
    · exact ⟨a,b,left_,right_,h⟩
    · exact ⟨b,a,right_,left_,IR.WordRelation.flip_sound h⟩

private theorem Schedule.before_last (c : Schedule p head members t given spans inputs fitted)
    (shape : p.decl.slots.length ≤ init.size) (passed : Guarded given init)
    (control : readArg init (.reg t.counter) = .ok x) (limit : readArg init t.limit = .ok z)
    (finalTest : ¬t.testHolds x.toNat z.toNat k)
    (inWord : let i := (x.toNat:Int)+t.phase+(k:Int)*t.step; 0 ≤ i ∧ i < UInt64.size)
    (path : Path inputs p policy members head init j pc s) (step : RawStep p policy pc s dst y)
    (site : pc = t.test) (inside : dst ≠ t.exit) : j ≠ k := by
  intro eq; subst j; subst pc
  obtain ⟨_,a,b,left_,right_,continues⟩ := test_active c.test step rfl inside
  have facts := (c.trace.facts shape passed path).2
  have u := equation_holds.mp (facts c.test.counter c.tested.1)
  have v := equation_holds.mp (facts c.test.limit c.tested.2)
  simp only [operand left_,operand right_,Form.eval_plus,Form.eval_term,Form.eval_literal,values,Range.seen control,
    operand limit,Int.one_mul,Int.zero_mul,Int.add_zero,Int.mul_comm t.step] at u v
  have h := a.toNat_lt
  have h' := b.toNat_lt
  have := z.toNat_lt
  dsimp only [UInt64.size] at inWord
  have countEq : (a.toNat : Int) = ↑x.toNat+t.phase+↑k*t.step := by omega
  have limitEq : b.toNat = z.toNat := by omega
  rw [limitEq] at continues
  exact finalTest (t.active_of_word continues countEq)


private theorem Path.size (path : Path inputs p policy members head init j pc s) : s.size = init.size := by
  induction path with
  | enter => rfl
  | edge _ _ _ step prior =>
    exact (Elision.same_size step.raw).symm.trans prior

/-- An original comparison must be taken between successive visits.
    The last comparison cannot take the continuation, even if earlier
    words wrapped or side exits were interspersed. -/
theorem Schedule.visits (c : Schedule p head members t given spans inputs fitted)
    (shape : p.decl.slots.length ≤ init.size) (passed : Guarded given init)
    (control : readArg init (.reg t.counter) = .ok x) (limit : readArg init t.limit = .ok z)
    (counted : t.count? x.toNat z.toNat = some count)
    (path : Path inputs p policy members head init j pc s) (used : pc ≠ t.test) : j < count := by
  obtain ⟨k,endAt,_,done⟩ := t.count_visits counted
  have inWord := t.last_in_word counted endAt
  obtain ⟨flags,cycle⟩ := Bool.and_eq_true_iff.mp c.control
  have outside : members.contains t.exit = false := by simpa using (Bool.and_eq_true_iff.mp flags).1
  suffices j ≤ k ∧ (t.postTest = false → pc ≠ head → j < k) by
    cases post : t.postTest
    · simp only [post,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq] at cycle
      simp [post] at endAt
      exact endAt ▸ this.2 post (by rwa [← cycle.1])
    · simp [post] at endAt; omega
  clear used
  induction path with
  | enter => exact ⟨Nat.zero_le _,fun _ impossible => (impossible rfl).elim⟩
  | @edge j pc s dst y path here there step prior =>
    have inside : dst ≠ t.exit := by intro eq; rw [eq,outside] at there; contradiction
    have active_ (test : pc = t.test) : j < k := by
      have := c.before_last shape passed control limit done inWord path step.raw test inside
      omega
    cases post : t.postTest
    · simp only [post,Bool.false_eq_true,if_false,Bool.and_eq_true,beq_iff_eq] at cycle
      have room : j < k := by
        by_cases atHead : pc = head
        · exact active_ (atHead.trans cycle.1.symm)
        · exact prior.2 post atHead
      simp only [beq_iff_eq]
      split <;> omega
    · simp only [post,if_true] at cycle
      refine ⟨?_,by simp⟩
      by_cases loops : dst = head
      · have hit := List.all_eq_true.mp cycle pc (by simpa using here)
        rcases Bool.or_eq_true_iff.mp hit with test|away
        · have := active_ (beq_iff_eq.mp test)
          simp [loops]; omega
        · have miss := target_accepted step.raw (· != head) fun ins hit => by simpa [hit] using away
          simp [loops] at miss
      · simpa [loops] using prior.1

theorem Schedule.site (c : Schedule p head members t given spans inputs fitted) (member : span ∈ spans)
    (code : Access.streamAt p span.pc = some a) :
    span.pc ≠ t.test ∧ a.owner = span.view ∧ a.width = span.width ∧
      atField span a ∈ c.trace.rows.getD span.pc [] := by
  have no : span.pc ≠ t.test := by
    intro h; unfold Access.streamAt at code; rw [h,c.test.site] at code; cases code
  have record := List.all_eq_true.mp c.indexed span member
  rw [records,fieldAt,code] at record
  by_cases fit : a.owner = span.view ∧ a.width = span.width
  · exact ⟨no,fit.1,fit.2,by simpa [fit,guard,List.contains_iff_mem] using record⟩
  · simp [fit,guard] at record; contradiction

/-- Extent and the complete source address agree with the stream.
    Substituting the native cursor therefore addresses the same element. -/
theorem Schedule.address (c : Schedule p head members t given spans inputs fitted) (member : span ∈ spans)
    (code : Access.streamAt p span.pc = some a)
    (shape : p.decl.slots.length ≤ init.size) (passed : Guarded given init)
    (control : readArg init (.reg t.counter) = .ok x) (limit : readArg init t.limit = .ok z)
    (counted : t.count? x.toNat z.toNat = some count)
    (base : readArg init span.base = .ok b)
    (path : Path inputs p policy members head init j span.pc s) (index : readArg s a.index = .ok v) :
    j < count ∧ extent s a.owner = extent init span.view ∧
      (v.toNat : Int) = span.index b.toNat j % 2^64 := by
  obtain ⟨away,owner,_,exact_⟩ := c.site member code
  obtain ⟨held,values_⟩ := c.trace.facts shape passed path
  refine ⟨c.visits shape passed control limit counted path away,by rw [owner]; exact held _ (List.mem_map.mpr ⟨_,member,rfl⟩),?_⟩
  have value := equation_holds.mp (values_ _ exact_)
  simp only [operand index,Form.eval_plus,Form.eval_literal,operand base] at value
  unfold Span.index
  have := v.toNat_lt
  omega


theorem Certified.active (cert : Certified p head members t given spans inputs fitted)
    (used : spans ≠ [] ∨ fitted ≠ [])
    (shape : p.decl.slots.length ≤ init.size) (entered : Entered p head members policy init)
    (passed : Guarded given init) (control : readArg init (.reg t.counter) = .ok x) :
    ∃ fixed, Guarded fixed init ∧ Nonempty (Schedule p head members t fixed spans inputs fitted) := by
  rcases cert with ⟨empty,none⟩ | live | ⟨entry,live⟩
  · simp [empty,none] at used
  · exact ⟨_,passed,live⟩
  · have h := entry.holds shape entered (zeroAt t.counter) (by simp)
    simp only [zeroAt,Form.eval_plus,Form.eval_literal,Form.eval_term,values,Range.seen control] at h
    have zero : x = 0 := UInt64.toNat_inj.mp (show x.toNat = 0 by omega)
    have both : Guarded ((t.counter,0) :: given) init := by
      intro i w hit
      by_cases same : i = t.counter
      · subst i
        simp at hit
        rwa [← hit,← zero]
      · apply passed
        simpa [List.lookup,beq_eq_false_iff_ne.mpr same] using hit
    exact ⟨_,both,live⟩

theorem Certified.address (cert : Certified p head members t given spans inputs fitted) (member : span ∈ spans)
    (code : Access.streamAt p span.pc = some a)
    (shape : p.decl.slots.length ≤ init.size) (entered : Entered p head members policy init)
    (passed : Guarded given init)
    (control : readArg init (.reg t.counter) = .ok x) (limit : readArg init t.limit = .ok z)
    (counted : t.count? x.toNat z.toNat = some count)
    (base : readArg init span.base = .ok b)
    (path : Path inputs p policy members head init j span.pc s) (index : readArg s a.index = .ok v) :
    a.width = span.width ∧ j < count ∧ extent s a.owner = extent init span.view ∧
      (v.toNat : Int) = span.index b.toNat j % 2^64 := by
  obtain ⟨_,ready,⟨c⟩⟩ := cert.active (.inl (List.ne_nil_of_mem member)) shape entered passed control
  exact ⟨(c.site member code).2.2.1,c.address member code shape ready control limit counted base path index⟩

end Vive.Core.Optimizer.Elision.Stream
