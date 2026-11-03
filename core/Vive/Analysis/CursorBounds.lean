import Vive.Analysis.CursorTransfer

namespace Vive.Analysis.Cursor

open System Language

private abbrev Procedure := Proc Standard.Ctx Standard.Op Standard.Cut

/-- Operands that choose the finite relational domain. The transfer graph
    determines which of these relations hold on each edge. -/
inductive Demand where
  | access (slot : Nat) (index : Arg) (store : Bool)
  | compare (left right : Arg)
  | other
  deriving Inhabited

def domain (code : Array Demand) (base : Array Bool) : Option {d : Domain // d.keys.size ≤ factLimit} := Id.run do
  let mut indices : _root_.Std.HashMap Nat (List Nat) := {}
  for ins in code do
    if let .access s (.reg i) _ := ins then
      let seen := indices.getD s []
      if seen.length < 2 && !seen.contains i then indices := indices.insert s (i :: seen)
  let mut pair := none
  for pc in [:code.size] do
    if base[pc]?.getD false then continue
    let .access s (.reg i) store := code[pc]! | continue
    let some [b,a] := indices[s]? | continue
    let candidate := (s, i, if i == a then b else a)
    if store then
      pair := some candidate
      break
    if pair.isNone then pair := some candidate
  let some (slot,i,j) := pair | return none
  let demanded := #[Term.word (.reg i), .word (.reg j)]
  let mut terms := demanded ++ #[.size slot, .word (.lit 0), .word (.lit 1)]
  for ins in code do
    if (terms.size + 1) * terms.size > factLimit then break
    if let .compare a b := ins then
      let other := if demanded.contains (.word a) then some b else if demanded.contains (.word b) then some a else none
      if let some t := other then
        unless terms.contains (.word t) do terms := terms.push (.word t)
  let d := Domain.ofTerms terms
  if h : d.keys.size ≤ factLimit then return some ⟨d,h⟩ else return none

private def select (f : Procedure) (base : Array Bool) := domain (f.blocks.toArray.map fun (_,ins) =>
  match ins with
  | .prim (.inl (.system (.load _ s i))) .. => .access s i false
  | .prim (.inl (.system (.store s i _))) .. => .access s i true
  | .prim (.inl (.system (.test _ a b))) .. => .compare a b
  | _ => .other) base

private structure Checked (d : Domain) (c : Change) where
  action : Action
  sound : ∀ {f x y}, Valid d f x → c.permits x y → Valid d (action.eval (closure d) f) y

private def checked (d : Domain) (c : Change) : Checked d c := ⟨lower d c, lower_sound⟩

private abbrev Cache (d : Domain) := _root_.Std.HashMap Change (Σ c, Checked d c)

/-- Identical operations share their compiled queries, including across blocks.
    A cache hit is used only for its own machine effect. -/
private def cache (d : Domain) (graph : Bounds.Graph) : Cache d := Id.run do
  let mut plans : Cache d := {}
  for edges in graph do
    for (_,effect) in edges do
      let c := change effect
      unless plans.contains c do plans := plans.insert c ⟨c, checked d c⟩
  return plans

private def resolve (plans : Cache d) (c : Change) : Checked d c :=
  match plans[c]? with
  | some ⟨source,plan⟩ => if matchKey : source = c then matchKey ▸ plan else checked d c
  | none => checked d c

private abbrev Graph := Array (List (Nat × Action))

private def prepare (plans : Cache d) (g : Bounds.Graph) : Graph :=
  g.map fun edges => edges.map fun (dst, effect) => (dst, (resolve plans (change effect)).action)

private def transfer (g : Graph) (post : Kernel) (pc : Nat) (facts : Facts) : List (Nat × Facts) :=
  (g[pc]?.getD []).map fun (dst,action) => (dst, action.eval post facts)

def solve (d : Domain) (g : Bounds.Graph) (entry : Facts := #[]) :=
  forward g.size entry join (transfer (prepare (cache d g) g) (closure d))

private theorem transfer_sound {g : Bounds.Graph} (valid : Valid d old x)
    (step : Bounds.Step g pc x dst y) : ∃ out,
    (dst,out) ∈ transfer (prepare (cache d g) g) (closure d) pc old ∧ Valid d out y := by
  obtain ⟨effect,member,taken⟩ := step
  let plan := resolve (cache d g) (change effect)
  refine ⟨_, List.mem_map.mpr ⟨(dst,plan.action),?_,rfl⟩, plan.sound valid (change_sound taken)⟩
  cases hit : g[pc]? with
  | none => simp [hit] at member
  | some es =>
    simp [hit] at member
    simp only [prepare,Array.getElem?_map,hit,Option.map_some,Option.getD_some]
    exact List.mem_map.mpr ⟨(dst,effect),member,rfl⟩

private theorem on_visit (accepted : solve d graph entry = some table) (startOK : Valid d entry start)
    (trace : Visit (Bounds.Step graph) start pc x) :
    ∃ facts, (table[pc]?).join = some facts ∧ Valid d facts x := by
  exact facts_on_visit accepted startOK
    (fun joined valid => beq_iff_eq.mp joined ▸ join_right valid) transfer_sound trace

def admitted (d : Domain) (facts : Option Facts) (ins : Instr Standard.Op Standard.Cut) := Id.run do
  let some facts := facts | return false
  let some (s,i) := Bounds.access ins | return false
  return d.read facts (.word i) (.size s) == .strict

theorem inBounds_on_visit (solved : solve d graph entry = some table) (initial : Valid d entry start)
    (trace : Visit (Bounds.Step graph) start pc x) (found : (table[pc]?).join = some facts)
    (strict : d.read facts (.word i) (.size s) = .strict) (argument : ∃ w, i.eval x = some w) :
    Bounds.InBounds x s i := by
  obtain ⟨actual,atPC,valid⟩ := on_visit solved initial trace
  obtain rfl := Option.some.inj (atPC.symm.trans found)
  have lower := d.read_sound valid (.word i) (.size s)
  rw [strict] at lower
  obtain ⟨w,hw⟩ := argument
  exact bound_of_value lower hw

theorem admitted_sound (solved : solve d graph entry = some table) (initial : Valid d entry start)
    (trace : Visit (Bounds.Step graph) start pc x) (accessed : Bounds.access ins = some (s,i))
    (argument : ∃ w, i.eval x = some w) (hit : admitted d (table[pc]?).join ins = true) : Bounds.InBounds x s i := by
  obtain ⟨facts, found, _⟩ := on_visit solved initial trace
  rw [found] at hit
  have strict : d.read facts (.word i) (.size s) = .strict := by simpa [admitted,accessed,Id.run] using hit
  exact inBounds_on_visit solved initial trace found strict argument

/-- Reuse the existing bounds pass. A closed cursor solution can establish
    additional guards. Missing witnesses or exhausted flow leave the base
    decision intact. The checker still checks the entire original program. -/
def analyze (f : Procedure) : Array Bool :=
  let base := Bounds.analyze f
  match select f base with
  | none => base
  | some d => match solve d.val (Bounds.graph f) with
    | none => base
    | some table => f.blocks.toArray.mapIdx fun pc (_,ins) =>
      base[pc]?.getD false || admitted d.val (table[pc]?).join ins

theorem analyze_sound {f : Procedure} (trace : Visit (Bounds.Step (Bounds.graph f)) start pc x)
    (atPC : f.blocks[pc]? = some (ctx, ins)) (accessed : Bounds.access ins = some (s,i))
    (argument : ∃ w, i.eval x = some w) (elided : (analyze f)[pc]? = some true) :
    Bounds.InBounds x s i := by
  have base (h : (Bounds.analyze f)[pc]? = some true) := Bounds.analyze_sound trace atPC accessed h
  unfold analyze at elided
  cases selected : select f (Bounds.analyze f) with
  | none => exact base (by simpa [selected] using elided)
  | some d =>
    cases solved : solve d.val (Bounds.graph f) with
    | none => exact base (by simpa [selected,solved] using elided)
    | some table =>
      simp only [selected, solved, Array.getElem?_mapIdx, List.getElem?_toArray, atPC] at elided
      have both : ((Bounds.analyze f)[pc]?.getD false || admitted d.val (table[pc]?).join ins) = true :=
        Option.some.inj elided
      rcases Bool.or_eq_true_iff.mp both with known | cursor
      · exact base (by simpa using (Option.getD_eq_iff.mp known))
      · exact admitted_sound solved (by intro j a b o _ empty; simp at empty) trace accessed argument cursor

end Vive.Analysis.Cursor
