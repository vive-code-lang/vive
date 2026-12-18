-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Derivation
import Vive.Core.SSA.SlotSet

/-! Find earlier SSA names using the same predecessor paths for every
    slot. A path records the slots written on the way. Looking up an
    untouched slot returns a site and a proof that its name reaches
    the use through the individual edges. -/
namespace Vive.Core.SSA.Builder.History

private theorem Named.uniform (order : cfg.predecessors[pc]! = e :: es)
    (first : Incoming cfg e i v) (rest : ∀ k ∈ es, Incoming cfg k i v) : Named cfg pc i v := by
  by_cases self : v = .param pc i
  · rw [self]; exact .parameter
  let rows := (e :: es).reverse.map (fun k => (k,v))
  refine .common rows (by simp [rows,order,Function.comp_def]) ?_ ?_
  · simp [rows,or_imp,forall_and,first]
    rintro _ _ k mem rfl rfl
    exact rest _ mem
  · cases h : (e :: es).reverse with
    | nil => simp at h
    | cons k ks =>
      simp only [rows,h,List.map_cons]
      simp [Value.commonBy?,self,List.all_eq_true]

private abbrev Names := Nat → Value → Prop

private abbrev Carries (d : SlotSet) (from_ to_ : Names) :=
  ∀ i, ¬d.contains i → ∀ v, from_ i v → to_ i v

private theorem Carries.trans (a : Carries d p q) (b : Carries e q r) : Carries (d.join e) p r :=
  fun i h v src =>
    let miss := SlotSet.misses _ _ h
    b i miss.2 v (a i miss.1 v src)

/-- A link records writes since its parent and since a more distant
    ancestor. Both paths carry every unmodified name to this site. -/
private inductive Chain where
  | missing
  | root (pc : Nat)
  | link (pc depth start : Nat) (parent : Chain) (direct : SlotSet) (jump : Chain) (via : SlotSet) (child : Nat)
  deriving Inhabited

@[inline] private def Chain.pc : Chain → Nat
  | .missing => 0
  | .root k | .link k .. => k

@[inline] private def Chain.depth : Chain → Nat
  | .link _ n .. => n
  | _ => 0

@[inline] private def Chain.start : Chain → Nat
  | .missing => 0
  | .root k | .link _ _ k .. => k

private def Chain.valid (cfg : CFG) : Chain → Prop
  | .link k _ _ parent direct jump via _ =>
    valid cfg parent ∧ valid cfg jump ∧
    Carries direct (Named cfg parent.pc) (Named cfg k) ∧ Carries via (Named cfg jump.pc) (Named cfg k)
  | _ => True

private abbrev Reaches (cfg : CFG) (pc : Nat) (t : Chain) :=
  t.valid cfg ∧ ∀ i v, Named cfg t.pc i v → Named cfg pc i v

private abbrev Route (cfg : CFG) (pc : Nat) := {t // Reaches cfg pc t}

@[inline] private def Route.root (cfg : CFG) (pc : Nat) : Route cfg pc :=
  ⟨.root pc,True.intro,fun _ _ src => src⟩

private structure Path (cfg : CFG) (target : Names) where
  route : Chain
  dirty : SlotSet
  valid : route.valid cfg
  link : Carries dirty (Named cfg route.pc) target

@[inline] private def Path.map (t : Path cfg p) (proof : ∀ i v, p i v → q i v) : Path cfg q :=
  ⟨t.route,t.dirty,t.valid,fun i h v src => proof i v (t.link i h v src)⟩

/-- Two jumps of equal length and the new link form a jump of length
    1, 3, 7 and so on. Keep the first link after the root reachable
    and record the first child after the target of each jump. -/
@[inline] private def Path.longer (x : Path cfg p) (here : Nat) : Path cfg p × Nat :=
  match x with
  | ⟨.link _ n _ _ _ (.link _ m _ _ _ top low child) high _,dirty,h,pass⟩ =>
    if top.depth != 0 && n-m == m-top.depth then
      (⟨top,low.join (high.join dirty),h.2.1.2.1,h.2.1.2.2.2.trans (h.2.2.2.trans pass)⟩,child)
    else (x,here)
  | _ => (x,here)

@[inline] private def Path.connect (x : Path cfg (Named cfg pc)) : Route cfg pc :=
  let (j,child) := x.longer pc
  ⟨.link pc (x.route.depth+1) x.route.start x.route x.dirty j.route j.dirty child,
    ⟨x.valid,j.valid,x.link,j.link⟩,fun _ _ src => src⟩

@[inline] private def Path.collapse (x : Path cfg p) : Path cfg p :=
  match x with
  | ⟨.link _ _ _ last d _ _ _,w,ok,pass⟩ =>
    if h : d=w then ⟨last,w,ok.1,fun i n v src => pass i n v (ok.2.2.1 i (h.symm ▸ n) v src)⟩
    else x
  | _ => x

@[inline] private def Path.extend (x : Path cfg (Named cfg pc)) : Route cfg pc :=
  if h : x.dirty.empty then ⟨x.route,x.valid,fun i => x.link i (x.dirty.empty_miss h i)⟩
  else x.collapse.connect

@[inline] private def Chain.step (x : Chain) (h : x.valid cfg) (bound : Nat)
    (k : (t : Chain) → (d : SlotSet) → t.valid cfg → Carries d (Named cfg t.pc) (Named cfg x.pc) → Option α) : Option α :=
  match x with
  | .link _ _ _ parent edge jump via _ =>
    if jump.depth ≥ bound then k jump via h.2.1 h.2.2.2
    else k parent edge h.1 h.2.2.1
  | _ => none

@[inline] private def Chain.firstChild : Chain → Nat
  | .link _ _ _ _ _ _ _ k => k
  | r => r.pc

private abbrev Bridge (cfg : CFG) (target : Names) (x y : Chain) (d : SlotSet) :=
  ∀ i, ¬d.contains i → ∀ v, Named cfg x.pc i v → Named cfg y.pc i v → target i v

private theorem Bridge.left (a : Carries e (Named cfg t.pc) (Named cfg x.pc))
    (ok : Bridge cfg target x y d) : Bridge cfg target t y (e.join d) :=
  fun i h v l r =>
    let miss := SlotSet.misses _ _ h
    ok i miss.2 v (a i miss.1 v l) r

private theorem Bridge.flip (ok : Bridge cfg target x y d) : Bridge cfg target y x d :=
  fun i h v r l => ok i h v l r

/-- Align the depths of two histories and walk them back together.
    If both jumps pass through the same first child of their target,
    take a direct step to avoid going past a closer common site. -/
private partial def meet (x y : Chain) (d : SlotSet) (hx : x.valid cfg) (hy : y.valid cfg)
    (ok : Bridge cfg target x y d) : Option (Path cfg target) :=
  if eq : x.pc = y.pc then some ⟨x,d,hx,fun i h v src => ok i h v src (eq ▸ src)⟩
  else if x.depth = y.depth then
    let bound := if x.firstChild = y.firstChild then x.depth else 0
    x.step hx bound fun a edge ha l =>
      y.step hy bound fun b via hb r =>
        meet a b (via.join (edge.join d)) ha hb (Bridge.left r (Bridge.left l ok).flip).flip
  else if x.depth > y.depth then
    x.step hx y.depth fun t e ht undo => meet t y (e.join d) ht hy (Bridge.left undo ok)
  else
    y.step hy x.depth fun t e ht undo => meet x t (e.join d) hx ht (Bridge.left undo ok.flip).flip

@[inline] private def Path.common (x : Path cfg p) (y : Path cfg q) :
    Option (Path cfg fun i v => p i v ∧ q i v) :=
  meet x.route y.route (x.dirty.join y.dirty) x.valid y.valid fun i h v a b =>
    let miss := SlotSet.misses _ _ h
    ⟨x.link i miss.1 v a,y.link i miss.2 v b⟩

private partial def Path.rewind (x : Path cfg p) (pc bound : Nat) : Option {d // Carries d (Named cfg pc) p} :=
  if h : x.route.pc = pc then some ⟨x.dirty,h ▸ x.link⟩
  else if x.route.depth ≤ bound then none else x.route.step x.valid bound fun t d valid carry =>
    rewind ⟨t,d.join x.dirty,valid,carry.trans x.link⟩ pc bound

abbrev Table (cfg : CFG) :=
  {ts : Array Chain // ∀ (pc : Nat) t, t ≠ .missing → ts[pc]? = some t → Reaches cfg pc t}

private def Table.empty (cfg : CFG) : Table cfg :=
  ⟨Array.replicate cfg.predecessors.size .missing,by
    intro pc t h hit
    simp [Array.getElem?_replicate] at hit
    exact (h hit.2.symm).elim⟩

@[inline] private def Table.at (ts : Table cfg) (pc : Nat) : Route cfg pc :=
  match eq : ts.val[pc]? with
  | none => Route.root cfg pc
  | some t =>
    if h : t matches .missing then Route.root cfg pc
    else ⟨t,ts.property pc t (by rintro rfl; contradiction) eq⟩

@[inline] private def Table.save (ts : Table cfg) (pc : Nat) (t : Route cfg pc) : Table cfg :=
  ⟨ts.val.setIfInBounds pc t.val,by
    intro k u known hit
    by_cases bound : pc < ts.val.size
    · by_cases eq : pc = k
      · subst k
        simp [bound] at hit
        exact hit ▸ t.property
      · exact ts.property k u known (by simpa [bound,eq] using hit)
    · exact ts.property k u known (by simpa [Array.setIfInBounds,bound] using hit)⟩

private instance : Inhabited (Table cfg) := ⟨Table.empty cfg⟩

private def written (m : SlotSet) (ws : List (Nat × Definition)) :=
  ws.foldl (fun b item => b.join (SlotSet.one item.1)) m

private theorem kept_of (ws : List (Nat × Definition)) (h : ¬(written m ws).contains i) :
    ¬m.contains i ∧ ws.lookup i = none := by
  induction ws generalizing m with
  | nil => exact ⟨h,rfl⟩
  | cons w ws ih =>
    obtain ⟨k,d⟩ := w
    obtain ⟨miss,rest⟩ := ih (m:=m.join (SlotSet.one k)) h
    have miss := SlotSet.misses _ _ miss
    have ne : i ≠ k := by rintro rfl; exact miss.2 (SlotSet.contains_one _)
    exact ⟨miss.1,by simp [List.lookup,beq_false_of_ne ne,rest]⟩

@[inline] private def Table.arrival (ts : Table cfg) (e : Edge) : Option (Path cfg (Incoming cfg e)) :=
  match e with
  | .entry => none
  | .from prev side =>
    let t := ts.at prev
    let ws := cfg.effects[prev]!.changes side
    some ⟨t.val,written .nil ws,t.property.1,fun i h v src =>
      .kept ((SiteEffects.lookup_changes _ _).symm.trans (kept_of ws h).2) (t.property.2 i v src)⟩

/-- A backedge that still carries the provisional parameter contributes
    no new value. The other edge alone supplies the name. -/
private theorem Named.backedge (order : cfg.predecessors[pc]! = [back,first])
    (initial : Incoming cfg first i v) (loop : Incoming cfg back i (.param pc i)) : Named cfg pc i v := by
  by_cases self : v = .param pc i
  · rw [self]; exact .parameter
  refine .common [(first,v),(back,.param pc i)] (by simp [order]) ?_ ?_
  · simpa [or_imp,forall_and] using And.intro initial loop
  · simp [Value.commonBy?,self]

private def Table.follow (ts : Table cfg) (x : Path cfg p) (edges : List Edge)
    (ok : ∀ i v, p i v → (∀ e ∈ edges, Incoming cfg e i v) → target i v) : Option (Path cfg target) :=
  match edges with
  | [] => some (x.map (fun i v h => ok i v h (by simp)))
  | e :: es => do
    let y ← ts.arrival e
    let path ← x.common y
    follow ts path es fun i v h rest => ok i v h.1 (by simpa [or_imp,forall_and] using And.intro h.2 rest)

@[inline] private def Table.collect (ts : Table cfg) (pc : Nat) : Option (Path cfg (Named cfg pc)) := do
  match order : cfg.predecessors[pc]! with
  | [] => none
  | [e] => return (← ts.arrival e).map (fun _ _ src => .sole order src)
  | e :: f :: es =>
    let x ← ts.arrival e
    if x.route.start == pc then
      if h : es = [] then
        let y ← ts.arrival f
        let back ← x.rewind pc 0
        let loop : Carries back.val (Incoming cfg f) (Named cfg pc) :=
          fun i n _ src => Named.backedge (by simpa [h] using order) src (back.property i n _ .parameter)
        return ⟨y.route,y.dirty.join back.val,y.valid,y.link.trans loop⟩
    ts.follow x (f::es) fun _ _ h rest => Named.uniform order h rest

private def Table.assign (ts : Table cfg) (pc : Nat) : Route cfg pc :=
  match ts.collect pc with
  | none => Route.root cfg pc
  | some path => path.extend

@[inline] private def Table.done (ts : Table cfg) (pc : Nat) : Bool :=
  !(ts.val[pc]! matches .missing)

/-- Follow predecessors that occur later in the instruction array.
    Pending sites serve as roots until all their predecessors finish. -/
private partial def Table.visit (ts : Table cfg) (pc : Nat) (parents : List Edge)
    (stack : List (Nat × List Edge)) : Table cfg :=
  match parents with
  | [] =>
    let r := ts.assign pc
    let out := ts.save pc r
    match stack with
    | [] => out
    | (k,rest)::more => visit out k rest more
  | .from prev _ :: tail =>
    if ts.done prev then visit ts pc tail stack
    else visit (ts.save prev (Route.root cfg prev)) prev cfg.predecessors[prev]! ((pc,tail)::stack)
  | .entry :: tail => visit ts pc tail stack

/-- Propagate resolved histories in source order. Inside a cycle the
    first traversal found paths starting at the provisional header.
    Keep those for reads in the body so loop analyses can find each
    live name at the header. Later sites use the resolved history. -/
def Table.compute (cfg : CFG) : Table cfg := Id.run do
  let mut ts := Table.empty cfg
  let mut bodies : List ((k : Nat) × Route cfg k) := []
  for h : pc in [:cfg.predecessors.size] do
    let edges := cfg.predecessors[pc]
    if ts.done pc then
      let before := ts.at pc
      if (ts.at before.val.start).val.start != before.val.start then
        bodies := ⟨pc,before⟩ :: bodies
    else if let .from later _ :: _ := edges then
      if pc < later then
        ts := (ts.save pc (Route.root cfg pc)).visit pc edges []
        continue
    ts := ts.save pc (ts.assign pc)
  for ⟨pc,path⟩ in bodies do ts := ts.save pc path
  return ts

abbrev Previous (cfg : CFG) (pc i : Nat) := {k // ∀ v, Named cfg k i v → Named cfg pc i v}

private def Chain.find (r : Chain) (ok : r.valid cfg) (i : Nat) : Previous cfg r.pc i :=
  match r with
  | .link pc _ _ direct edge skip high _ =>
    if h : ¬high.contains i then
      let found := find skip ok.2.1 i
      ⟨found.val,fun v src => ok.2.2.2 i h v (found.property v src)⟩
    else if h : ¬edge.contains i then
      let found := find direct ok.1 i
      ⟨found.val,fun v src => ok.2.2.1 i h v (found.property v src)⟩
    else ⟨pc,fun _ h => h⟩
  | .missing => ⟨0,fun _ h => h⟩
  | .root pc => ⟨pc,fun _ h => h⟩

@[inline] private def Route.find (r : Route cfg pc) (i : Nat) : Previous cfg pc i :=
  let found := r.val.find r.property.1 i
  ⟨found.val,fun v src => r.property.2 i v (found.property v src)⟩

/-- Return an earlier site from which a name for this slot can be carried. -/
@[inline] def Table.source (ts : Table cfg) (pc i : Nat) : Previous cfg pc i :=
  (ts.at pc).find i

private abbrev Cover (cfg : CFG) (es : List Edge) (i : Nat) (v : Value) := ∀ e ∈ es, Incoming cfg e i v
private abbrev SharedPath (cfg : CFG) (es : List Edge) (n : Nat) := Option (Path cfg (Cover cfg (es.take n)))

/-- Share paths for contiguous groups of incoming edges across all
    parameters at a join. A group holds a suffix of the original list
    and the number of edges to read from it. -/
inductive Plan (cfg : CFG) : List Edge → Nat → Type where
  | run (common : SharedPath cfg es n) : Plan cfg es n
  | merge (common : SharedPath cfg es (m+n)) (left : Plan cfg es m) (right : Plan cfg ys n)
      (split : ys = es.drop m) : Plan cfg es (m+n)

@[inline] private def Plan.path : Plan cfg es n → SharedPath cfg es n
  | .run p | .merge p .. => p

/-- A run that cannot supply additional names can be read edge by edge
    whenever the common path does not supply the requested name. -/
@[inline] private def Plan.canFlatten (t : Plan cfg es n) (common : SharedPath cfg ys m) : Bool :=
  match t with
  | .run p =>
    if n ≤ 1 then true else match p,common with
    | none,_ => true
    | some a,some b => a.dirty = b.dirty
    | _,_ => false
  | _ => false

private def Plan.combine (a : Plan cfg es m) (b : Plan cfg ys n) (at_ : ys = es.drop m) : Plan cfg es (m+n) :=
  let common : SharedPath cfg es (m+n) := do
    let u ← a.path
    let v ← b.path
    let both ← u.common v
    return both.map fun i k h e mem => by
      rw [List.take_add,←at_] at mem
      exact (List.mem_append.mp mem).elim (h.1 e) (h.2 e)
  if a.canFlatten common && b.canFlatten common then .run common else .merge common a b at_

/-- Consume n edges and return the remaining suffix. Building both
    children this way visits the input list just once. -/
private def Plan.build (ts : Table cfg) (es : List Edge) (n : Nat) :
    Plan cfg es n × {tail : List Edge // tail = es.drop n} :=
  match n with
  | 0 => (.run none,⟨es,rfl⟩)
  | 1 => match es with
    | [] => (.run none,⟨[],rfl⟩)
    | e::rest =>
      let p : SharedPath cfg (e::rest) 1 := (ts.arrival e).map fun t => t.map fun _ _ h => by simpa [Cover] using h
      (.run p,⟨rest,rfl⟩)
  | k+2 =>
    let mid := (k+2)/2
    let rem := (k+2)-mid
    have eq : mid + rem = k+2 := by omega
    let left := build ts es mid
    let right := build ts left.2.val rem
    (eq ▸ combine left.1 right.1 left.2.property,
      ⟨right.2.val,by rw [right.2.property,left.2.property,List.drop_drop,eq]⟩)
termination_by n

def Plan.make (ts : Table cfg) (keys : List Edge) : Plan cfg keys keys.length :=
  (build ts keys keys.length).1

@[inline] def Plan.source? (p : Plan cfg es n) (i : Nat) :
    Option {k // ∀ v, Named cfg k i v → Cover cfg (es.take n) i v} :=
  if n ≤ 1 then none else match p.path with
  | some t => if h : ¬t.dirty.contains i then some ⟨t.route.pc,t.link i h⟩ else none
  | none => none

end Vive.Core.SSA.Builder.History
