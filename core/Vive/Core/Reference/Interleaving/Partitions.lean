-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Rights
import Vive.Core.Reference.Interleaving.Windows
import Vive.Core.Reference.Interleaving.WindowSources
import Vive.Core.Reference.Interleaving.FieldSource
import Vive.Core.CallTargets

namespace Vive.Core.Reference.Interleaving.Hosted

/-- A pair of live input descriptors needs separation if the first
    one authorizes writes. Both extents use their declared element size. -/
def Incompatible (f : CheckedProc) (i : Nat) (g : CheckedProc) (j : Nat) :=
  Schedule.descriptor f i && editable f.decl i && Schedule.descriptor g j

def Windows (xs : List Nat) (ws : List CallWindow) :=
  (∀ w ∈ ws, w.position < xs.length) ∧ (ws.map (·.position)).Nodup

instance (xs ws) : Decidable (Windows xs ws) := by unfold Windows; infer_instance

structure InputRange where
  slot : Nat
  size : Nat
  window? : Option CallWindow
  coordinate : Coordinate

abbrev Roots := InputRange → InputRange → Bool

def Roots.inputs (rs : List Record) (q : CheckedProc) : Roots := fun x y =>
  Incompatible q x.slot q y.slot && x.size == width rs q.decl x.slot && y.size == width rs q.decl y.slot

/-- Match the physical destinations of a verified split, in either order. -/
def WindowFact.separates : WindowFact → Roots
  | .column _ => fun _ _ => false
  | .split left right size => fun a b =>
    a.size == size && b.size == size &&
      ((a.slot == left && b.slot == right) || (a.slot == right && b.slot == left))

def Roots.available (rs : List Record) (q : CheckedProc) (facts : List WindowFact) : Roots :=
  fun a b => Roots.inputs rs q a b || facts.any (·.separates a b)

/-- Distinct inputs inherit the caller's separation. For a repeated
    actual, compare preflight windows or the fields of a common parent. -/
def InputRange.apart (x y : InputRange) (roots : Roots) :=
  x.window?.all (·.stride == x.size) = true ∧ y.window?.all (·.stride == y.size) = true ∧
  if x.slot = y.slot then x.size = y.size ∧ (windowsApart x.window? y.window? ∨ x.coordinate.separate y.coordinate)
  else roots x y = true

instance (x y roots) : Decidable (InputRange.apart x y roots) := by unfold InputRange.apart; infer_instance

abbrev InputRanges (n : Nat) := Fin n → Option InputRange

/-- The same sources can be compared within one call or between
    sibling frames. Only conflicts require both sources to be known. -/
def Division (roots : Roots) (f : CheckedProc) (xs : InputRanges n)
    (g : CheckedProc) (ys : InputRanges m) (cross : Bool) :=
  ∀ (i : Fin n) (j : Fin m), (cross = true ∨ i.val ≠ j.val) → Incompatible f i g j →
    (xs i).any fun a => (ys j).any fun b => decide (a.apart b roots)

instance (roots f g cross) (xs : InputRanges n) (ys : InputRanges m) :
    Decidable (Division roots f xs g ys cross) := by unfold Division; infer_instance

def callRanges (rs : List Record) (f : CheckedProc) (xs : List Nat) (ws : List CallWindow) : InputRanges xs.length :=
  fun i => some ⟨xs[i],width rs f.decl i,Entry.window ws i,.unknown⟩

abbrev Carrier := Nat → Nat → Option InputRange

def field? (row : List WindowFact) : Carrier := fun slot size =>
  (Column.pick row slot size).map fun c => ⟨c.slot,c.size,none,c.coordinate⟩

def fieldRanges (rs : List Record) (row : List WindowFact) (child : CheckedProc)
    (xs : List Nat) (ws : List CallWindow) : InputRanges xs.length := fun i =>
  let n := width rs child.decl i
  if (Entry.window ws i).all (·.stride == n) then
    field? row xs[i] n <|> callRanges rs child xs ws i
  else callRanges rs child xs ws i

abbrev Selections (p : Checked) (q : CheckedProc) (pc : Nat) (child : CheckedProc)
    (xs : List Nat) (ws : List CallWindow) :=
  let inputs := callRanges p.records child xs ws
  Division (Roots.inputs p.records q) child inputs child inputs false ∨
    let row := WindowFact.atPC p q pc
    let fields := fieldRanges p.records row child xs ws
    Division (Roots.available p.records q row) child fields child fields false

def incoming (p : Checked) (parent : CheckedProc) : Carrier := fun slot size =>
  (incomingSlot? p parent slot).map fun src => ⟨src,size,none,.unknown⟩

/-- Resolve unchanged descriptors before following returned grants. -/
def returnedGrants (p : Checked) (parent child : CheckedProc) (xs : List Nat) (ws : List CallWindow) : Carrier :=
  fun slot size => incoming p parent slot size <|>
    (windowSource? p child xs ws slot size).map fun src =>
      ⟨xs[src]!,width p.records child.decl src,Entry.window ws src,.unknown⟩

def projected (p : Checked) (q : CheckedProc) (row : List WindowFact) : Carrier :=
  fun slot size => incoming p q slot size <|> field? row slot size <|> some ⟨slot,size,none,.unknown⟩

def Carrier.worker (source : Carrier) (rs : List Record) (f : CheckedProc) (arm : Parallel.Arm) :
    InputRanges arm.slots.length := fun i => source arm.slots[i] (width rs f.decl i)

abbrev Gates (source : Carrier) (rs : List Record) (roots : Roots) (gate : Parallel.Site) (l r : CheckedProc) :=
  let x := source.worker rs l gate.left
  let y := source.worker rs r gate.right
  Division roots l x r y true ∧ Division roots r y l x true

def windowGrants (p : Checked) (parent : CheckedProc) (gate : Parallel.Site) (l r child : CheckedProc)
    (xs : List Nat) (ws : List CallWindow) :=
  decide (Windows xs ws ∧ Gates (returnedGrants p parent child xs ws) p.records (Roots.inputs p.records parent) gate l r)

/-- Every incoming edge to the dispatch must complete a checked call. -/
def publishedBy (p : Checked) (at_ : Nat) (accept : CheckedProc → List Nat → List CallWindow → Bool) : Instr → Bool
  | .jump k => k != at_
  | .step op y n => n != at_ && (y != at_ || match op with
      | .call name _ xs ws => (p.findProc? name).any fun f => f.decl.nativeLeaf.isNone && accept f xs ws
      | _ => false)
  | _ => true

def grantedGate (p : Checked) (q : CheckedProc) (pc : Nat) (gate : Parallel.Site) (l r : CheckedProc) :=
  decide (Gates (incoming p q) p.records (Roots.inputs p.records q) gate l r) ||
    (pc != 0 && q.code.all (publishedBy p pc (windowGrants p q gate l r))) ||
    decide (let row := WindowFact.atPC p q pc
            Gates (projected p q row) p.records (Roots.available p.records q row) gate l r)

@[inline] def partitionSite (p : Checked) (reaches : List String) (q : CheckedProc) (pc : Nat) : Instr → Bool
  | .step (.call name _ xs ws) .. => (p.findProc? name).any fun child =>
      !reaches.contains child.decl.name || (reaches.contains q.decl.name && xs.length == child.decl.args.length && decide (Windows xs ws) &&
        decide (Selections p q pc child xs ws))
  | .step .joinStart .. => reaches.contains q.decl.name && (Parallel.site q pc).toOption.any fun gate =>
      (p.findProc? gate.left.name).any fun l => (p.findProc? gate.right.name).any fun r =>
        grantedGate p q pc gate l r
  | _ => true

private def dividedSites (p : Checked) (names : List String) (bodies : List CheckedProc) (reaches : List String) :=
  bodies.length == names.length && bodies.all fun q => Analysis.Indexed.allArray q.code (partitionSite p reaches q)

/-- Only callers that can dispatch workers need to propagate exclusivity.
    The reader independently checks closure on every concrete call edge. -/
structure Partitions (p : Checked) (names : List String) where
  reaches : List String
  closed : dividedSites p names (names.filterMap p.findProc?) reaches = true

def divideFor (p : Checked) (name : String) (names : List String) : Except Failure (Partitions p names) := do
  let bodies := names.filterMap p.findProc?
  let seeds := (bodies.filter Parallel.hasGate).map (·.decl.name)
  let reaches ← (callerClosure bodies seeds).mapError fun why => ⟨name,none,why⟩
  if proof : dividedSites p names bodies reaches then return ⟨reaches,proof⟩
  for q in bodies do
    if let some pc := (List.range q.code.size).find? (fun i => !partitionSite p reaches q i q.code[i]!) then
      let reason := match q.code[pc]! with
        | .step (.call child ..) .. => s!"cannot establish exclusive input windows for '{child}'"
        | _ => "sibling windows lack separate incoming sources"
      throw ⟨q.decl.name,some pc,reason⟩
  throw ⟨name,none,"unresolved dispatch ancestors"⟩

def divide (c : Certificate source p name) := divideFor p name c.frame.names

theorem Partitions.site {pc : Nat} (cert : Partitions p names) (known : Registered p names q)
    (atPC : q.code[pc]? = some ins) : partitionSite p cert.reaches q pc ins := by
  obtain ⟨name,whereAt,resolved⟩ := known
  have member := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert.closed).2 q
    (List.mem_filterMap.mpr ⟨name,whereAt,resolved⟩)
  exact Analysis.Indexed.allArray_at member atPC

/-- Recover the actual completed call, even if several control edges
    can enter the same dispatch. -/
theorem Path.afterCall {accept : CheckedProc → List Nat → List CallWindow → Bool} {goal : Prop}
    (steps : Path p policy q start pc s) (nonzero : pc ≠ 0)
    (prior : q.code.all (publishedBy p pc accept))
    (post : ∀ {k before xs ws actual parents child j out},
      Path p policy q start k before →
      prepareCall before xs ws = .ok (some (actual,parents)) →
      Path p policy child (entrySlots child actual) j out → child.code[j]? = some (.ret true) → accept child xs ws →
      s = restoreArgs (moveArgs before xs) xs (restoreParents parents out) → goal) : goal := by
  have checked {k : Nat} {ins} (at_ : q.code[k]? = some ins) : publishedBy p pc accept ins := by
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp at_
    exact Array.all_eq_true.mp prior _ bound
  cases steps with
  | entry => contradiction
  | jump _ site | denied _ site | windowRefused _ site =>
    have link := checked site
    simp [publishedBy] at link
  | op _ site ran =>
    have link := checked site
    simp only [publishedBy,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at link
    split at link
    · have only := link.2.resolve_left (by simp)
      split at only <;> contradiction
    · exact (link.1 rfl).elim
  | scheduled _ site observed =>
    have link := checked site
    cases observed <;> simp [publishedBy] at link <;> split at link <;> simp at link
  | native _ site _ resolved leaf =>
    have link := checked site
    simp [publishedBy,Checked.findProc?_eq,resolved,leaf] at link
    split at link <;> simp at link
  | call past site prep resolved body exitAt =>
    have link := checked site
    simp only [publishedBy,Checked.findProc?_eq,resolved,Option.any_some,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at link
    split at link
    next good =>
      exact post past prep body (good ▸ exitAt) (link.2.resolve_left (by simp)).2 rfl
    next => exact (link.1 rfl).elim

end Vive.Core.Reference.Interleaving.Hosted
