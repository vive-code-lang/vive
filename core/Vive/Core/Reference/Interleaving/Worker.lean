-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification
import Vive.Identifier.Distinct
import Vive.Analysis.Membership
import Vive.Core.Reference.Interleaving.Primitive
import Vive.Core.Reference.Machine
import Vive.Analysis.Reachable
import Vive.Core.Check.Capabilities
import Vive.Core.Requirements.Structural
import Vive.Std.Runtime

namespace Vive.Core.Reference.Interleaving

def noGrants : Standard.Local := (([],{owned := {}}),none,none)
def plainCut : Standard.Cut := ((0,{}),.right,.right)

/-- Check the *complete* owner and loan inventory, including suspended
    product payloads. Equal runtime values still have independent tokens. -/
def Conserves (entry row : Row) : Prop :=
  (tokens row).Perm (tokens entry) ∧ (tokens row).Nodup

private def increasing (lo : Nat) : List Nat → Bool
  | [] => true
  | i :: ids => lo ≤ i && increasing (i+1) ids

private theorem increasing_unique (ok : increasing lo xs) :
    xs.Nodup ∧ ∀ i ∈ xs, lo ≤ i := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨nodup,above⟩ := ih tail
    simp only [List.nodup_cons,List.forall_mem_cons]
    have bound := of_decide_eq_true head
    exact ⟨⟨fun h => Nat.lt_irrefl x (above x h),nodup⟩,bound,
      fun i h => Nat.le_trans bound (Nat.le_of_lt (above i h))⟩

private theorem sameTokens {xs ys : List Nat} (unique : xs.Nodup)
    (size : xs.length = ys.length) (inside : ∀ i ∈ xs, i ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    have perm := List.perm_cons_erase (inside x (by simp))
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    refine (List.Perm.cons x (ih tail (by simpa [perm.length_eq] using size) ?_)).trans perm.symm
    intro i member
    exact (List.mem_erase_of_ne (fun eq : i = x => fresh (eq ▸ member))).mpr (inside _ (by simp [member]))

/-- Unchanged inventories in declaration order need no set. When an
    argument moves, compare counts and require every distinct input
    token in the new row. This also rules out duplicate holders. -/
instance (entry row : Row) : Decidable (Conserves entry row) :=
  let held := tokens row
  let given := tokens entry
  decidable_of_iff ((held = given ∨
      given.length = held.length ∧ Analysis.withMembers given.length held given.all) ∧
      (increasing 0 given ∨ allDistinct given)) (by
    change _ ↔ held.Perm given ∧ held.Nodup
    simp only [allDistinct_iff,Analysis.withMembers,List.all_eq_true,List.contains_iff_mem]
    constructor
    · intro ⟨order,unique⟩
      have h := unique.elim (fun p => (increasing_unique p).1) id
      have perm : given.Perm held := by
        rcases order with same | ⟨n,sub⟩
        · rw [same]
        · exact sameTokens h n sub
      exact ⟨perm.symm,h.perm perm⟩
    · intro ⟨perm,h⟩
      exact ⟨.inr ⟨perm.length_eq.symm,fun _ => perm.mem_iff.mpr⟩,.inr (h.perm perm)⟩)

def Cell.isPayload (c : Cell) := c matches .payload ..

def Returns (d : Proc) (entry row : Row) (ok : Bool) : Prop :=
  (∀ i : Fin d.args.length,
    row[i.val]!.present = d.liveOnExit ok d.args[i] ∧
    (d.args[i].ty.isBorrowed = true → row[i.val]! = entry[i.val]!) ∧
    row[i.val]!.isPayload = false) ∧
  (∀ j : Fin row.size, (row[j.val]!).token.isSome = true → j.val < d.args.length) ∧
  (∀ j : Fin d.locals.length, d.locals[j].canForget = false → d.locals[j].byteSource.isNone → row[d.args.length+j.val]! = .empty)

/-- Share the declaration arrays and short-circuit the checks at each return. -/
instance (d entry row ok) : Decidable (Returns d entry row ok) := by
  let args := d.args.toArray
  let locals := d.locals.toArray
  have arg (i : Fin d.args.length) : d.args[i] = args[i.val]'(by simp [args]) := by simp [args]
  have local_ (i : Fin d.locals.length) : d.locals[i] = locals[i.val]'(by simp [locals]) := by simp [locals]
  unfold Returns
  simp only [arg, local_, Decidable.imp_iff_not_or]
  infer_instance

def Inventory (p : Checked) (q : CheckedProc) (args s : Slots) : Prop :=
  ∃ row, Realizes args row s ∧ Conserves (inputs p q) row

def Finished (p : Checked) (q : CheckedProc) (args s : Slots) (ok : Bool) : Prop :=
  ∃ row, Realizes args row s ∧ Conserves (inputs p q) row ∧ Returns q.decl (inputs p q) row ok

theorem Finished.occupancy (done : Finished p q args s ok) (i : Fin q.decl.args.length) :
    s[i.val]!.isSome = q.decl.liveOnExit ok q.decl.args[i] := by
  obtain ⟨_,h,_,exits⟩ := done
  exact (Cell.occupation (h.slot i.val)).trans (exits.1 i).1

/-- A procedure may run with different incoming tokens and permissions.
    Neither the call stack nor the scheduling order is part of this key. -/
structure Scope where
  name : Option String
  input : Row
  grants : Row
  deriving DecidableEq, Inhabited

/-- At a given instruction, hash occupancy and loan origins. Equality
    still checks full value types, projections and grants. -/
private def rowHash (a : Row) :=
  a.foldl (init := (0 : UInt64)) fun acc c => mixHash acc (match c with
    | .alias view => hash view
    | .empty => 0
    | .value _ => 1
    | .localRef _ | .localSpan | .localSlice _ => 2
    | .subslice j _ | .derived j _ | .words j _ | .reference j _ | .slice j _
    | .bytes j .. | .owned j | .boxed j _ | .payload j _ => j.toUInt64 + 3)

instance : Hashable Scope where
  hash k := mixHash (hash k.name) (rowHash k.input)

def Scope.proc (k : Scope) (p : Checked) (root : CheckedProc) :=
  k.name.elim (.ok root) (Machine.findProc p)

def Scope.root (p : Checked) (q : CheckedProc) : Scope := ⟨none,inputs p q,inputs p q⟩

/-- Retain a write permission only if the callee has a mutable view
    formal for that token. A read-only reborrow cannot regrant writing. -/
def Scope.child (parent : Scope) (name : String) (callee : CheckedProc) (given : Row) : Scope :=
  let writes := (callee.decl.args.zip given.toList).filterMap fun (s,cell) =>
    if s.ty.isExclusiveView then cell.token else none
  ⟨some name,given,Array.ofFn fun j : Fin parent.grants.size =>
    if writes.contains j.val then parent.grants[j.val] else .empty⟩

structure Point where
  scope : Scope
  pc : Nat
  row : Row
  deriving DecidableEq

instance : Hashable Point where
  hash i := mixHash (mixHash (hash i.scope.name) (hash i.pc)) (rowHash i.row)

def Scope.start (k : Scope) (q : CheckedProc) : Point := ⟨k,0,withLocals q k.input⟩

def Point.child (a : Point) (f : CheckedProc) (name : String) (xs : List Nat) :=
  a.scope.child name f (gatherArgs a.row xs)

def Point.next (a : Point) (yes no : Nat) (ok : Bool) (row : Row) : Point :=
  ⟨a.scope,if ok then yes else no,row⟩

def Point.resume (a : Point) (xs : List Nat) (yes no : Nat) (res : Bool × Row) :=
  a.next yes no res.1 (restoreArgs (vacate a.row xs) xs res.2)

def Point.park (a : Point) (fork : Parallel.Site) := vacate a.row (fork.left.slots ++ fork.right.slots)

def Point.join (a : Point) (fork : Parallel.Site) (left right : Bool × Row) : Point :=
  let row := restoreArgs (restoreArgs (a.park fork) fork.left.slots left.2) fork.right.slots right.2
  ⟨a.scope,fork.continuation left.1 right.1,row⟩

abbrev Replies := Std.HashMap Scope Edges

def Point.calls (a : Point) (replies : Replies) (f : CheckedProc) (name : String) (xs : List Nat) (y n : Nat) :=
  let key := a.child f name xs
  key.start f :: (replies.getD key []).map (a.resume xs y n)

def Point.fork (a : Point) (replies : Replies) (s : Parallel.Site) (l r : CheckedProc) :=
  let left := a.child l s.left.name s.left.slots
  let right := a.child r s.right.name s.right.slots
  left.start l :: right.start r :: {a with pc := s.unstarted} ::
    (replies.getD left []).flatMap fun x => (replies.getD right []).map (a.join s x)

structure Body (p : Checked) (name : String) where
  proc : CheckedProc
  found : Machine.findProc p name = .ok proc
  plain : proc.decl.nativeLeaf.isSome = false

private def body (p : Checked) (name : String) : Option (Body p name) :=
  match found : Machine.findProc p name with
  | .error _ => none
  | .ok f =>
    if f.decl.isMethod || (p.methods.lookup name).isSome then none
    else if ok : f.decl.nativeLeaf.isSome = false then some ⟨f,found,ok⟩
    else none

/-- The serial gate uses the admission policy. If the scheduler always
    launches, both serial outcomes must enter the first worker. -/
def serialGate (total : Bool) (start refused : Nat) := !total || start == refused

/-- Suspended and running slots together must retain the exact input
    inventory. This also proves that siblings never share an owner token. -/
structure Fork (p : Checked) (f : CheckedProc) (a : Point) where
  site : Parallel.Site
  found : Parallel.site f a.pc = .ok site
  replay : serialGate f.decl.body[a.pc]!.totalFork site.leftPC site.unstarted
  left : Body p site.left.name
  right : Body p site.right.name
  cut : Capabilities.forkCut f site left.proc.decl right.proc.decl = plainCut
  partition : Conserves a.scope.input
    (gatherArgs a.row site.left.slots ++ gatherArgs a.row site.right.slots ++ a.park site)

def Fork.l (f : Fork p q a) := a.child f.left.proc f.site.left.name f.site.left.slots
def Fork.r (f : Fork p q a) := a.child f.right.proc f.site.right.name f.site.right.slots

private def fork? (p : Checked) (q : CheckedProc) (a : Point) : Option (Fork p q a) := do
  match hit : Parallel.site q a.pc with
  | .error _ => none
  | .ok s =>
    let l ← body p s.left.name
    let r ← body p s.right.name
    if ok : serialGate q.decl.body[a.pc]!.totalFork s.leftPC s.unstarted ∧ Capabilities.forkCut q s l.proc.decl r.proc.decl = plainCut ∧
        Conserves a.scope.input (gatherArgs a.row s.left.slots ++ gatherArgs a.row s.right.slots ++ a.park s) then
      return ⟨s,hit,ok.1,l,r,ok.2.1,ok.2.2⟩
    none

inductive At (p : Checked) (f : CheckedProc) (replies : Replies) (a : Point) : Instr → List Point → Prop where
  | jump : At p f replies a (.jump dst) [{a with pc := dst}]
  | step (rule : Rule a.scope.grants a.row op edges) :
      At p f replies a (.step op y n) (edges.filterMap fun (ok,row) =>
        if ok || op.canTakeFailure then some (a.next y n ok row) else none)
  | call (callee : Body p name) (cut : Capabilities.callCut f a.pc callee.proc.decl = plainCut)
      (partition : Conserves a.scope.input (gatherArgs a.row xs ++ vacate a.row xs)) :
      At p f replies a (.step (.call name types xs []) y n) (a.calls replies callee.proc name xs y n)
  | fork (gate : Fork p f a) :
      At p f replies a (.step .joinStart y n) (a.fork replies gate.site gate.left.proc gate.right.proc)
  | finish (result : Returns f.decl a.scope.input a.row ok) : At p f replies a (.ret ok) []

/-- Keep one setup path in the emitted reader for all primitive opcodes. -/
inductive StepKind (op : Op) where
  | fork (site : op = .joinStart)
  | call (name : String) (ts : List Ty) (xs : List Nat) (ws : List CallWindow) (site : op = .call name ts xs ws)
  | setup

def stepKind : (op : Op) → StepKind op
  | .joinStart => .fork rfl
  | .call name ts xs ws => .call name ts xs ws rfl
  | _ => .setup

private def analyze (p : Checked) (q : CheckedProc) (replies : Replies) (a : Point) :
    (ins : Instr) → Option {cs // At p q replies a ins cs}
  | .jump _ => some ⟨_,.jump⟩
  | .step op .. => match op, stepKind op with
    | _, .call name _ xs [] rfl => do
      let callee ← body p name
      if ok : Capabilities.callCut q a.pc callee.proc.decl = plainCut ∧
          Conserves a.scope.input (gatherArgs a.row xs ++ vacate a.row xs) then
        return ⟨_,.call callee ok.1 ok.2⟩
      none
    | _, .call .. => none
    | _, .fork rfl => (fork? p q a).map fun f => ⟨_,.fork f⟩
    | op, .setup => (classify p q a.scope.grants a.row op).map fun rule => ⟨_,.step rule.property⟩
  | .ret ok => if h : Returns q.decl a.scope.input a.row ok then some ⟨_,.finish h⟩ else none
  | .fault => none

structure ValidAt (p : Checked) (q : CheckedProc) (replies : Replies) (i : Point) (xs : List Point) : Prop where
  conserved : Conserves i.scope.input i.row
  code : ∃ f ins, i.scope.proc p q = .ok f ∧ (i.pc = 0 → knownLocals f i.scope.input) ∧
    f.code[i.pc]? = some ins ∧ At p f replies i ins xs

private def checkAt (p : Checked) (q : CheckedProc) (replies : Replies) (i : Point) :
    Option {xs // ValidAt p q replies i xs} := do
  if ok : Conserves i.scope.input i.row then
    match callee : i.scope.proc p q with
    | .error _ => none
    | .ok f =>
      match found : f.code[i.pc]? with
      | none => none
      | some ins =>
        if ready : i.pc ≠ 0 ∨ knownLocals f i.scope.input then
          let row ← analyze p f replies i ins
          return ⟨row.val,ok,f,ins,callee,Decidable.imp_iff_not_or.mpr ready,found,row.property⟩
        none
  none

private def expand (p : Checked) (q : CheckedProc) (replies : Replies) (i : Point) : Result (List Point) :=
  match checkAt p q replies i with
  | some h => .ok h.val
  | none => .error s!"{i.pc} {i.scope.name.getD q.decl.name}"

/-- Only a nested frame supplies replies to a continuation. A root
    return already proves its own exit, including when the body recurs
    as a named child elsewhere in the same analysis. -/
private def result? (p : Checked) (q : CheckedProc) (i : Point) : Option Bool := do
  guard i.scope.name.isSome
  let f ← (i.scope.proc p q).toOption
  let .ret ok ← f.code[i.pc]? | none
  return ok

private def Complete (p : Checked) (q : CheckedProc) (replies : Replies) (points : List Point) : Prop :=
  ∀ i ∈ points, ∀ ok ∈ result? p q i, (ok,i.row) ∈ replies.getD i.scope []

private def known (p : Checked) (q : CheckedProc) (replies : Replies) (i : Point) :=
  (result? p q i).all fun ok => (replies.getD i.scope []).contains (ok,i.row)

private theorem complete_of_empty (done : points.dropWhile (known p q replies) = []) :
    Complete p q replies points := by
  induction points with
  | nil => simp [Complete]
  | cons i rest ih =>
    rw [List.dropWhile_cons] at done
    split at done
    · simp only [Complete,List.forall_mem_cons]
      refine ⟨?_,ih done⟩
      cases h : result? p q i <;> simp_all [known]
    · contradiction

structure Worker (p : Checked) (q : CheckedProc) where
  ordinary : q.decl.nativeLeaf.isSome = false
  replies : Replies
  points : List Point
  /-- Reuse the solved root's formal shapes at each capture. -/
  formal : {row : Row // row = inputs p q}
  first : (Scope.root p q).start q ∈ points
  complete : Complete p q replies points
  closed : ∀ i ∈ points, ∃ xs, ValidAt p q replies i xs ∧ ∀ j ∈ xs, j ∈ points

theorem Worker.ready (c : Worker p q) {k : Scope} (member : k.start f ∈ c.points)
    (proc : k.proc p q = .ok f) : knownLocals f k.input := by
  obtain ⟨_,atPC,_⟩ := c.closed _ member
  obtain ⟨_,_,same,known,_⟩ := atPC.code
  cases Except.ok.inj (same.symm.trans proc)
  exact known rfl

theorem Worker.reply (c : Worker p q) (member : i ∈ c.points)
    (proc : i.scope.proc p q = .ok f) (ret : f.code[i.pc]? = some (.ret ok)) (nested : i.scope.name.isSome) :
    (ok,i.row) ∈ c.replies.getD i.scope [] :=
  c.complete i member ok (by simp [result?,guard,nested,proc,Except.toOption,ret])

abbrev Failure := Certification.Failure

private def boundary (ins : Option Instr) : String :=
  match ins with
  | some (.step (.call target ..) ..) => s!"worker call to '{target}' lacks a whole, ungranted transfer"
  | some (.step .joinStart ..) => "worker dispatch lacks a disjoint, ungranted partition"
  | some (.step (.protocol ..) ..) => "worker uses a protocol grant"
  | some (.step (.drop ..) ..) => "worker disposal outside the exact transfer proof"
  | some (.ret _) => "worker exit does not preserve the captured inventory and declared occupancy"
  | some .fault => "worker can fault"
  | none => "worker branch leaves the instruction graph"
  | _ => "worker instruction has no matching rule for its incoming slots and ownership inventory"

private def update (p : Checked) (q : CheckedProc) (replies : Replies) (points : List Point) : Replies :=
  points.foldl (init := replies) fun table i =>
    match result? p q i with
    | none => table
    | some ok =>
      let prior := table.getD i.scope []
      if prior.contains (ok,i.row) then table else table.insert i.scope ((ok,i.row)::prior)

/-- Repeated calls on distinct input loans can expose one new entry
    per walk. Precompute leaf exits for the entry row. A caller can
    use them only if its actual inputs and permissions match. -/
private def prepare (p : Checked) (q : CheckedProc) (start : Point) (initial : Replies) : Replies := Id.run do
  let .ok flow := q.graph.flow.get | return initial
  -- Use the entry row in serial workers. A nested dispatch needs a
  -- fresh partition at its gate and may fall outside this certificate.
  if flow.calls.length ≤ initial.size || q.code.any (· matches .step .joinStart ..) then return initial
  let mut fresh := tokens start.scope.input
  for (k,_) in initial do
    for i in tokens k.input do fresh := fresh.erase i
  let mut table := initial
  for h : pc in [:q.code.size] do
    if fresh.isEmpty then break
    let .step (.call name _ xs []) .. := q.code[pc] | continue
    unless flow.live[pc]! && xs.any fresh.contains do continue
    let some callee := body p name | continue
    let f := callee.proc
    unless f.graph.flow.get.toOption.any (·.calls.isEmpty) do continue
    let k := start.child f name xs
    for i in xs do fresh := fresh.erase i
    let .ok points := Analysis.Reachable.reachableFromRoots [k.start f] (expand p q {}) | continue
    table := update p q table points
  return table

/-- Check closure from the actual root, revisiting call sites as their
    reachable returns become known. On refusal preserve discovery order
    by resuming with the table from before precomputation. -/
private def solve (p : Checked) (q : CheckedProc) (plain : q.decl.nativeLeaf.isSome = false)
    (start : Point) (here : start = (Scope.root p q).start q)
    (replies : Replies) (retry : Option Replies) :
    Option (Except Failure (Worker p q)) :=
  match run : Analysis.Reachable.reachableFromRoots [start] (expand p q replies) with
  | .error message =>
    if let some prior := retry then solve p q plain start here prior none
    else some (.error (Id.run do
      let index :: names := message.splitOn " " | return ⟨q.decl.name,none,message⟩
      let some pc := index.toNat? | return ⟨q.decl.name,none,message⟩
      let n := String.intercalate " " names
      let f := (p.findProc? n).getD q
      return ⟨n,some pc,boundary f.code[pc]?⟩))
  | .ok points =>
    -- The known prefix would leave the reply table unchanged.
    let pending := points.dropWhile (known p q replies)
    if done : pending = [] then
      have reached := Analysis.Reachable.reachableFromRoots_exact run
      have shape : start.scope.input = inputs p q := by rw [here]; rfl
      some (.ok ⟨plain,replies,points,⟨_,shape⟩,(reached.2.1 _).mpr (.root (by simp [here])),complete_of_empty done,by
        intro i member
        obtain ⟨xs,hit,closed⟩ := reached.2.2 i member
        unfold expand at hit
        cases checked : checkAt p q replies i with
        | none => simp [checked] at hit
        | some proof =>
          simp only [checked,Option.elim_some,Except.ok.injEq] at hit
          exact ⟨xs,hit ▸ proof.property,closed⟩⟩)
    else
      let learned := update p q replies pending
      if replies.isEmpty then
        let table := prepare p q start learned
        solve p q plain start here table (if table.size == learned.size then none else some learned)
      else solve p q plain start here learned retry
partial_fixpoint

def worker (p : Checked) (q : CheckedProc) : Except Failure (Worker p q) :=
  if plain : q.decl.nativeLeaf.isSome = false then
    (solve p q plain _ rfl {} none).getD (.error ⟨q.decl.name,none,"worker analysis incomplete"⟩)
  else .error ⟨q.decl.name,none,"worker has no Reference body"⟩

end Vive.Core.Reference.Interleaving
