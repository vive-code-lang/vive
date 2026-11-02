import Vive.Values.CountdownRaw
import Vive.Values.CountdownFacts

namespace Vive.Values.Countdown
open Reference

structure Config where
  buffer : Nat
  index : Nat
  limit : Nat
  deriving DecidableEq

def Config.slots (c : Config) := [c.buffer,c.index,c.limit]
def Config.project (c : Config) (s : Slots) : State :=
  ⟨length s c.buffer,Range.word s c.index,Range.word s c.limit⟩

def Config.preserves (c : Config) (changed : Option (List Nat)) : Event :=
  match changed with
  | some ds => if ds.any c.slots.contains then .forget else .keep
  | none => .forget

def Config.event (c : Config) (ok : Bool) : Op → Event
  | .len dst src =>
    if dst = c.limit ∧ src = c.buffer then .measure else c.preserves (some [dst])
  | .take buf elem =>
    if buf = c.buffer ∧ elem ∉ c.slots then if ok then .taken else .keep else .forget
  | .exchange buf _ elem =>
    if buf = c.buffer ∧ elem ∉ c.slots then .keep else .forget
  | .bin .sub dst (.reg src) (.lit n) =>
    if dst = c.index ∧ n = 1 then
      if src = c.limit then .fromLimit else if src = c.index then .decrement else .forget
    else c.preserves (some [dst])
  | .cmp .lt _ (.reg dst) =>
    if ok then
      if dst = c.index then .positiveIndex else if dst = c.limit then .positiveLimit else .keep
    else .keep
  | .cmp .. => .keep
  | .call .. => .forget
  | op => c.preserves (Range.writtenSlots ok op)

def Config.edges (c : Config) : Instr → List (Nat × Event)
  | .jump dst => [(dst,.keep)]
  | .step op yes no => [(yes,c.event true op),(no,c.event false op)]
  | _ => []

def Config.graph (c : Config) (proc : CheckedProc) := proc.code.map c.edges
def Step (g : Array (List (Nat × Event))) (pc : Nat) (s : State) (dst : Nat) (t : State) :=
  ∃ e, (dst,e) ∈ g[pc]?.getD [] ∧ e.permits s t

private def advance (g : Array (List (Nat × Event))) (pc : Nat) (f : Facts) :=
  (g[pc]?.getD []).map fun (dst,e) => (dst,e.apply f)

def Config.solve (c : Config) (proc : CheckedProc) :=
  Optimize.forward proc.code.size {} join (advance (c.graph proc))

variable {c : Config} {before after start slots : Slots} {proc : CheckedProc} {ok : Bool}

private theorem Config.pairs (unique : c.slots.Nodup) :
    c.buffer ≠ c.index ∧ c.buffer ≠ c.limit ∧ c.index ≠ c.limit := by
  simpa [Config.slots,List.nodup_cons,not_or,and_assoc] using unique

private theorem Config.project_eq (same : ∀ i ∈ c.slots, after[i]? = before[i]?) :
    c.project after = c.project before := by
  have len := length_eq (same c.buffer (by simp [Config.slots]))
  have idx := word_eq (same c.index (by simp [Config.slots]))
  have lim := word_eq (same c.limit (by simp [Config.slots]))
  simp only [Config.project,len,idx,lim]

private theorem Config.preserved
    (same : ∀ i, i ∉ changed → after[i]? = before[i]?) :
    (c.preserves (some changed)).permits (c.project before) (c.project after) := by
  change (if changed.any c.slots.contains then Event.forget else .keep).permits
    (c.project before) (c.project after)
  split
  · trivial
  · apply Config.project_eq
    intro i member
    apply same
    intro written
    rename_i outside
    exact outside (List.any_eq_true.mpr ⟨i,written,List.contains_iff_mem.mpr member⟩)

private theorem Config.ordinary (raw : runOp policy before mem op = .ok out) :
    (c.preserves (Range.writtenSlots out.ok op)).permits (c.project before) (c.project out.slots) := by
  cases known : Range.writtenSlots out.ok op with
  | none => trivial
  | some changed => exact c.preserved (Range.reference_writes raw known)

private theorem Config.words_preserved (unique : c.slots.Nodup) (outside : elem ∉ c.slots)
    (same : ∀ i, i ∉ [c.buffer,elem] → after[i]? = before[i]?) :
    Range.word after c.index = Range.word before c.index ∧
    Range.word after c.limit = Range.word before c.limit := by
  obtain ⟨bi,bl,il⟩ := c.pairs unique
  have ei : elem ≠ c.index := fun eq => outside (eq ▸ (by simp [Config.slots]))
  have el : elem ≠ c.limit := fun eq => outside (eq ▸ (by simp [Config.slots]))
  exact ⟨word_eq (same _ (by simp [Ne.symm bi,Ne.symm ei])),
    word_eq (same _ (by simp [Ne.symm bl,Ne.symm el]))⟩

private theorem Config.measure_permits (unique : c.slots.Nodup)
    (raw : runOp policy before mem (.len c.limit c.buffer) = .ok out) :
    Event.measure.permits (c.project before) (c.project out.slots) := by
  obtain ⟨bi,bl,il⟩ := c.pairs unique
  have same := Range.reference_writes raw (changed := [c.limit]) rfl
  exact ⟨length_eq (same _ (by simp [bl])),word_eq (same _ (by simp [il])),measured (Ne.symm bl) raw⟩

private theorem Config.take_permits (unique : c.slots.Nodup) (outside : elem ∉ c.slots)
    (raw : runOp policy before mem (.take c.buffer elem) = .ok out) :
    (if out.ok then Event.taken else .keep).permits (c.project before) (c.project out.slots) := by
  have be : c.buffer ≠ elem := fun eq => outside (eq ▸ (by simp [Config.slots]))
  obtain ⟨shape,same⟩ := take_shape be raw
  obtain ⟨idx,lim⟩ := c.words_preserved unique outside same
  cases ok : out.ok
  · simp only [ok,Bool.false_eq_true,if_false] at shape ⊢
    exact shape ▸ rfl
  · simp only [ok,if_true] at shape ⊢
    exact ⟨shape,idx,lim⟩

private theorem Config.exchange_permits {index : Arg} (unique : c.slots.Nodup) (outside : elem ∉ c.slots)
    (raw : runOp policy before mem (.exchange c.buffer index elem) = .ok out) :
    Event.keep.permits (c.project before) (c.project out.slots) := by
  have be : c.buffer ≠ elem := fun eq => outside (eq ▸ (by simp [Config.slots]))
  obtain ⟨len,same⟩ := exchange_shape be raw
  obtain ⟨idx,lim⟩ := c.words_preserved unique outside same
  simp [Event.permits,Config.project,len,idx,lim]

private theorem Config.subtract_permits (unique : c.slots.Nodup)
    (raw : runOp policy before mem (.bin .sub c.index (.reg src) (.lit 1)) = .ok out) :
    (if src = c.limit then Event.fromLimit else if src = c.index then .decrement else .forget).permits
      (c.project before) (c.project out.slots) := by
  obtain ⟨bi,bl,il⟩ := c.pairs unique
  have same := Range.reference_writes raw (changed := [c.index]) rfl
  have len := length_eq (same c.buffer (by simp [bi]))
  have lim := word_eq (same c.limit (by simp [Ne.symm il]))
  split <;> rename_i selected
  · subst src
    exact ⟨len,lim,fun positive => predecessor positive raw⟩
  · split <;> rename_i selected'
    · subst src
      exact ⟨len,lim,fun positive => predecessor positive raw⟩
    · trivial

private theorem Config.compare_permits
    (raw : runOp policy before mem (.cmp .lt a (.reg dst)) = .ok out) :
    (c.event out.ok (.cmp .lt a (.reg dst))).permits (c.project before) (c.project out.slots) := by
  have same : c.project out.slots = c.project before :=
    Config.project_eq (fun i _ => Range.reference_writes raw (changed := []) rfl i (by simp))
  cases ok : out.ok
  · simpa [Config.event,ok,Event.permits] using same
  · simp only [Config.event,ok,if_true]
    split <;> rename_i selected
    · subst dst
      exact ⟨same,comparison_positive raw ok⟩
    · split <;> rename_i selected'
      · subst dst
        exact ⟨same,comparison_positive raw ok⟩
      · exact same

private theorem Config.run_permits (unique : c.slots.Nodup)
    (raw : runOp policy before mem op = .ok out) :
    (c.event out.ok op).permits (c.project before) (c.project out.slots) := by
  cases op <;> try exact c.ordinary raw
  case call => trivial
  case len dst src =>
    simp only [Config.event]
    split <;> rename_i selected
    · obtain ⟨rfl,rfl⟩ := selected
      exact c.measure_permits unique raw
    · exact c.ordinary raw
  case take buf elem =>
    simp only [Config.event]
    split <;> rename_i selected
    · obtain ⟨rfl,outside⟩ := selected
      exact c.take_permits unique outside raw
    · trivial
  case exchange buf index elem =>
    simp only [Config.event]
    split <;> rename_i selected
    · obtain ⟨rfl,outside⟩ := selected
      exact c.exchange_permits unique outside raw
    · trivial
  case bin fn dst a b =>
    cases fn <;> cases a <;> cases b <;> try exact c.ordinary raw
    case sub.reg.lit src n =>
      simp only [Config.event]
      split <;> rename_i selected
      · obtain ⟨rfl,rfl⟩ := selected
        exact c.subtract_permits unique raw
      · exact c.ordinary raw
  case cmp fn a b =>
    cases fn <;> cases b <;> try exact c.ordinary raw
    case lt.reg dst => exact c.compare_permits raw

private theorem step_edge (atPC : proc.code[pc]? = some (.step op yes no))
    (permit : (c.event ok op).permits s t) : Step (c.graph proc) pc s (if ok then yes else no) t := by
  refine ⟨_,?_,permit⟩
  cases ok <;> simp [Config.graph,Config.edges,atPC]

private theorem Config.project_visit (unique : c.slots.Nodup)
    (trace : Optimize.Visit (Range.RawStep proc policy) start pc slots) :
    Optimize.Visit (Step (c.graph proc)) (c.project start) pc (c.project slots) := by
  induction trace with
  | entry => exact .entry
  | next _ edge prior =>
    apply Optimize.Visit.next prior
    cases edge with
    | jump atPC => exact ⟨.keep,by simp [Config.graph,Config.edges,atPC],rfl⟩
    | op atPC raw => exact step_edge atPC (c.run_permits unique raw)
    | windowRefused atPC => exact step_edge (ok := false) atPC trivial
    | call atPC ok returned => exact step_edge (ok := ok) atPC trivial

structure Certificate (proc : CheckedProc) where
  config : Config
  distinct : config.slots.Nodup
  table : Array (Option Facts)
  closed : config.solve proc = some table

def Certificate.admits (cert : Certificate proc) (pc buffer : Nat) (index : Arg) : Bool :=
  buffer == cert.config.buffer && index == .reg cert.config.index &&
    (cert.table[pc]?).join.any (·.indexLT)

theorem Certificate.reference_bound (cert : Certificate proc)
    (history : History p policy proc start pc slots) (hit : cert.admits pc buffer index = true) :
    Range.word slots cert.config.index < length slots cert.config.buffer := by
  obtain ⟨facts,found,good⟩ := Optimize.facts_on_visit (meaning := Valid) cert.closed (by simp [Valid])
    (fun equal valid => beq_iff_eq.mp equal ▸ join_right valid)
    (fun valid step => by
      obtain ⟨event,member,permit⟩ := step
      exact ⟨_,List.mem_map.mpr ⟨(_,event),member,rfl⟩,Event.apply_sound valid permit⟩)
    (cert.config.project_visit cert.distinct (raw_history history))
  change (cert.table[pc]?).join = some facts at found
  obtain ⟨_,positive⟩ := Bool.and_eq_true_iff.mp hit
  simp only [found,Option.any_some] at positive
  exact good.2.2.2.2.1 positive

/-- An admitted site succeeds whenever the original actual operation returns
    an Effect. Malformed scalar/storage reads retain their original errors. -/
theorem Certificate.on_history (cert : Certificate proc)
    (history : History p policy proc start pc slots) (hit : cert.admits pc buffer index = true)
    (raw : runOp policy slots mem (.exchange buffer index elem) = .ok out) : out.ok = true := by
  have bound := cert.reference_bound history hit
  obtain ⟨tags,_⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨storage,cursor⟩ := Bool.and_eq_true_iff.mp tags
  have storage' : buffer = cert.config.buffer := beq_iff_eq.mp storage
  have cursor' : index = .reg cert.config.index := beq_iff_eq.mp cursor
  subst buffer index
  obtain ⟨⟨cap,cells⟩,read,next⟩ := bind_ok raw
  change bufferRead slots cert.config.buffer = .ok (cap,cells) at read
  obtain ⟨i,scalar,next⟩ := bind_ok next
  have seen : Range.word slots cert.config.index = i.toNat := by simp [Range.word,scalar,Except.toOption]
  rw [buffer_length read,seen] at bound
  obtain ⟨item,_,done⟩ := bind_ok next
  simp [IndexedBuffer.exchange,bound,pure,Except.pure] at done
  cases done
  rfl

theorem Certificate.on_prefix (cert : Certificate proc)
    (reach : Reachable p policy root args initial proc pc slots) (hit : cert.admits pc buffer index = true)
    (raw : runOp policy slots mem (.exchange buffer index elem) = .ok out) : out.ok = true := by
  obtain ⟨start,history⟩ := reach.history
  exact cert.on_history history hit raw

abbrev Plan (proc : CheckedProc) := List (Certificate proc)
def Plan.admits (plan : Plan proc) (pc buffer : Nat) (index : Arg) := plan.any (·.admits pc buffer index)

theorem Plan.on_history (plan : Plan proc)
    (history : History p policy proc start pc slots) (hit : plan.admits pc buffer index = true)
    (raw : runOp policy slots mem (.exchange buffer index elem) = .ok out) : out.ok = true := by
  obtain ⟨cert,_,accepted⟩ := List.any_eq_true.mp hit
  exact cert.on_history history accepted raw

theorem Plan.on_prefix (plan : Plan proc)
    (reach : Reachable p policy root args initial proc pc slots) (hit : plan.admits pc buffer index = true)
    (raw : runOp policy slots mem (.exchange buffer index elem) = .ok out) : out.ok = true := by
  obtain ⟨cert,_,accepted⟩ := List.any_eq_true.mp hit
  exact cert.on_prefix reach accepted raw

/-- Enumeration pairs actual register-indexed exchanges with measurements of
    that same storage. Only the independently closed CFG licenses a use. -/
def select (proc : CheckedProc) : Plan proc :=
  let accesses := (proc.code.toList.filterMap fun
    | .step (.exchange buf (.reg i) _) .. => some (buf,i)
    | _ => none).eraseDups
  let measures := (proc.code.toList.filterMap fun
    | .step (.len dst source) .. => some (dst,source)
    | _ => none).eraseDups
  (accesses.flatMap fun (buffer,index) => measures.filterMap fun (limit,source) =>
    if source = buffer then some (Config.mk buffer index limit) else none).filterMap fun cfg =>
    if distinct : cfg.slots.Nodup then
      match closed : cfg.solve proc with
      | some table => some ⟨cfg,distinct,table,closed⟩
      | none => none
    else none

end Vive.Values.Countdown
