-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Reader
import Vive.Compiler.Correspondence.WindowCalls
import Vive.Compiler.Correspondence.Iteration.History

/-! Observe delivery at a designated worker invocation. The same
    range automaton verifies that each continuing lap has exactly one
    returning call. Other calls, including those nested inside the
    designated worker, belong to their respective frame histories. -/
namespace Vive.Compiler.Correspondence.Iteration
open Core Reference Frame Frame.Order

def Range.watching (r : Range) (worker : String) := {r with delivery := Delivery.call worker}

/-- One returned invocation, its source position, frame and range index. -/
structure Occurrence (r : Range) (p : Order.Program) (dec : Proc) (policy : RunPolicy)
    (start : Slots) (name : String) where
  offset : UInt64
  pc : Nat
  before : Slots
  types : List Ty
  args : List Nat
  windows : List CallWindow
  status : Bool
  result : Slots
  reached : ∃ prior, Order.Authored p dec policy start pc before prior
  command : (p.read pc).bind instructionOp = some (.call name types args windows)
  read : readArg before (.reg r.index) = .ok offset
  reply : Reply p.graph policy (invocation before name types args windows) status result

def Occurrence.event (c : Occurrence r p d policy start n) :=
  Event.returned (invocation c.before n c.types c.args c.windows) c.status c.result

def Occurrence.index (c : Occurrence r p d policy start n) := c.offset.toNat

variable {r : Range} {p : Order.Program}

private theorem transfer_hidden (ok : allowed p.script pc op) (ran : Performs g d policy s op sample flag t) :
    returnedTo name sample = false := by
  cases ran <;> first | rfl | simp [allowed,transfer] at ok

def Accounts (r : Range) (p : Order.Program) (dec : Proc) (policy : RunPolicy) (start : Slots)
    (name : String) (events : List Event) (marks : List Mark) :=
  ∃ visits : List (Occurrence r p dec policy start name),
    visits.map Occurrence.index = positions .binder marks ∧ visits.map Occurrence.event = events.filter (returnedTo name)

private theorem append (one : Accounts r p d policy start name events marks)
    (more : Accounts r p d policy start name replies receipts) :
    Accounts r p d policy start name (events ++ replies) (marks ++ receipts) := by
  obtain ⟨xs,a,b⟩ := one
  obtain ⟨ys,c,e⟩ := more
  exact ⟨xs ++ ys,by simp [a,c,positions],by simp [b,e]⟩

private theorem receipt (valid : Valid r p start.size) (picked : r.delivery = .call name)
    (prior : Records r p d policy start pc s events marks)
    (site : p.read pc = some (.step op yes no)) (ran : Performs p.graph d policy s op sample ok t) :
    Accounts r p d policy start name [sample] (r.marks pc s ok sample t) := by
  unfold Accounts
  rw [Range.callbackPositions picked]
  by_cases hit : returnedTo name sample
  · simp only [hit,↓reduceIte,List.filter_cons,List.filter_nil]
    obtain ⟨_,phase,_,reached,_,holds⟩ := valid.progress prior
    have dispatch := (valid.control pc phase reached).2
    cases ran with
    | primitive _ | denied _ | scheduled _ | declined _ => contradiction
    | @returned recipient ts args ws status out reply =>
      have destination : recipient = name := by simpa [returnedTo,invocation] using hit
      cases destination
      simp [Range.dispatch,site,picked,Delivery.watches,targetOp] at dispatch
      rw [dispatch.1] at holds
      obtain ⟨i,_,read,_⟩ := holds
      let c : Occurrence r p d policy start _ :=
        ⟨i,pc,s,ts,args,ws,_,_,⟨_,records_iff.mp ⟨_,prior⟩⟩,by rw [site]; rfl,read,reply⟩
      exact ⟨[c],by rw [read]; rfl,rfl⟩
  · exact ⟨[],by simp [hit],by simp [hit]⟩

/-- The completed invocations in the actual event sequence are exactly
    the designated deliveries. Each carries the counter from its own
    caller frame and the preflight and result of that real call. -/
theorem Valid.invocations (valid : Valid r p start.size) (picked : r.delivery = .call name)
    (path : Records r p d policy start pc s events marks) : Accounts r p d policy start name events marks := by
  induction path with
  | begin => exact ⟨[],rfl,rfl⟩
  | jump _ _ ih => exact ih
  | action prior site ran ih => exact append ih (receipt valid picked prior site ran)
  | transfer _ local_ ran ih =>
    obtain ⟨xs,a,b⟩ := ih
    exact ⟨xs,a,by simp [b,transfer_hidden local_ ran]⟩

/-- The actual sublist of returned events corresponding to a range
    activation, after the callbacks of earlier activations. -/
def portion (name : String) (events : List Event) (pre part : List Mark) :=
  ((events.filter (returnedTo name)).drop (positions .binder pre).length).take (positions .binder part).length

theorem Accounts.during (h : Accounts r p d policy start name events (pre ++ .begin lo hi :: xs ++ post)) :
    ∃ visits : List (Occurrence r p d policy start name), visits.map Occurrence.index = positions .binder xs ∧
      visits.map Occurrence.event = portion name events pre xs := by
  obtain ⟨visits,indices,calls⟩ := h
  refine ⟨(visits.drop (positions .binder pre).length).take (positions .binder xs).length,?_,?_⟩
  · simp [List.map_take,List.map_drop,indices,positions,Mark.position,List.append_assoc]
  · simp [List.map_take,List.map_drop,calls,portion]

theorem Valid.callPrefix (valid : Valid r p start.size) (target : r.delivery = .call name)
    (trace : Records r p d policy start pc s events (pre ++ .begin lo hi :: xs ++ post))
    (inside : xs.all Mark.lap) :
    ∃ visits : List (Occurrence r p d policy start name),
      visits.map Occurrence.event = portion name events pre xs ∧
      visits.map Occurrence.index = List.range' lo visits.length ∧ visits.length ≤ hi-lo := by
  obtain ⟨calls,indices,observations⟩ := (valid.invocations target trace).during
  obtain ⟨_,walk⟩ := valid.follows trace
  have order := walk.ordered inside .binder
  rw [←indices,List.length_map] at order
  exact ⟨calls,observations,order⟩

theorem Valid.callExact (valid : Valid r p start.size) (target : r.delivery = .call name)
    (trace : Records r p d policy start pc s events (pre ++ .begin lo hi :: xs ++ .exhausted :: post))
    (inside : xs.all Mark.lap) :
    ∃ visits : List (Occurrence r p d policy start name),
      visits.map Occurrence.event = portion name events pre xs ∧
      visits.map Occurrence.index = List.range' lo (hi-lo) := by
  obtain ⟨calls,indices,observations⟩ := (valid.invocations target trace).during
  obtain ⟨_,walk⟩ := valid.follows trace
  exact ⟨calls,observations,indices.trans (walk.exactly inside .binder)⟩

/-- Choose a recorded source loop by its position in the script and
    a worker by its selected symbol. The reader certifies the call
    target in the same schedule as the source program. -/
structure CallRange (p : Order.Program) (width site : Nat) (target : String) where
  loop : Surface.Frame.CountLoop
  location : p.script.counts[site]? = some loop
  range : Range
  resolved : resolve p.script loop = .ok range
  valid : Valid (range.watching target) p width

def certifyCalls (p : Order.Program) (width site : Nat) (target : String) : Result (CallRange p width site target) := do
  match location : p.script.counts[site]? with
  | none => throw "missing lexical range site"
  | some loop =>
    match resolved : resolve p.script loop with
    | .error e => throw e
    | .ok range =>
      let checked ← certify (range.watching target) p width
      return ⟨loop,location,range,resolved,checked.down⟩

theorem CallRange.returned (checked : CallRange p q.decl.slots.length site name) (order : Order.Valid p q)
    (arity : args.size = q.decl.args.length)
    (execution : Provider.Execution p.graph policy oracle (Machine.frame q args) [] m host
      (.returned ok slots) final state) :
    let receiver := checked.range.watching name
    let start := entrySlots q args
    ∃ pc i events marks cursor, Order.Actual p.graph q policy start pc slots events ∧
      Records receiver p q.decl policy start i slots events marks ∧
      p.script.forms[i]? = some (.halt ok) ∧ Chain .outside marks cursor ∧
      Accounts receiver p q.decl policy start name events marks := by
  obtain ⟨pc,i,events,marks,cur,actual,trace,exit_,path⟩ := checked.valid.returned order arity execution
  have proof : Valid (checked.range.watching name) p (entrySlots q args).size := by
    simpa [entrySlots,Proc.slots,arity] using checked.valid
  exact ⟨pc,i,events,marks,cur,actual,trace,exit_,path,proof.invocations rfl trace⟩

end Vive.Compiler.Correspondence.Iteration
