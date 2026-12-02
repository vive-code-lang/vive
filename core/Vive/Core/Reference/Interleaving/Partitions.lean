-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Rights
import Vive.Core.Reference.Interleaving.Windows
import Vive.Core.CallEffects

namespace Vive.Core.Reference.Interleaving.Hosted

/-- A pair of live input descriptors needs separation if the first
    one authorizes writes. Both extents use their declared element size. -/
def Incompatible (f : CheckedProc) (i : Nat) (g : CheckedProc) (j : Nat) :=
  Schedule.descriptor f i && editable f.decl i && Schedule.descriptor g j

def Windows (xs : List Nat) (ws : List CallWindow) :=
  (∀ w ∈ ws, w.position < xs.length) ∧ (ws.map (·.position)).Nodup

instance (xs ws) : Decidable (Windows xs ws) := by unfold Windows; infer_instance

/-- Distinct inputs inherit the caller's separation. For a repeated
    actual, separation comes from the same preflight operands as Core. -/
def Division (rs : List Record) (q f : CheckedProc) (xs : List Nat) (ws : List CallWindow)
    (g : CheckedProc) (ys : List Nat) (vs : List CallWindow) (cross : Bool) :=
  ∀ (i : Fin xs.length) (j : Fin ys.length), (cross = true ∨ i.val ≠ j.val) → Incompatible f i g j →
    if xs[i] = ys[j] then width rs f.decl i = 1 ∧ width rs g.decl j = 1 ∧
      windowsApart (Entry.window ws i) (Entry.window vs j) = true
    else Incompatible q xs[i] q ys[j] = true ∧
      width rs f.decl i = width rs q.decl xs[i] ∧ width rs g.decl j = width rs q.decl ys[j]

instance (rs q f xs ws g ys vs cross) : Decidable (Division rs q f xs ws g ys vs cross) := by
  unfold Division; infer_instance

def Gates (rs : List Record) (q : CheckedProc) (gate : Parallel.Site) (left right : CheckedProc) : Prop :=
  Division rs q left gate.left.slots [] right gate.right.slots [] true ∧
  Division rs q right gate.right.slots [] left gate.left.slots [] true

instance (rs q gate l r) : Decidable (Gates rs q gate l r) := by unfold Gates; infer_instance

def partitionSite (p : Checked) (reaches : List String) (q : CheckedProc) (pc : Nat) : Bool :=
  match q.code[pc]? with
  | some (.step (.call name _ xs ws) ..) => (p.findProc? name).any fun child =>
      !reaches.contains child.decl.name || (reaches.contains q.decl.name && xs.length == child.decl.args.length && decide (Windows xs ws) &&
        decide (Division p.records q child xs ws child xs ws false))
  | some (.step .joinStart ..) => reaches.contains q.decl.name && (Parallel.site q pc).toOption.any fun gate =>
      (p.findProc? gate.left.name).any fun l => (p.findProc? gate.right.name).any fun r =>
        decide (Gates p.records q gate l r)
  | _ => true

private def dividedSites (p : Checked) (names reaches : List String) :=
  names.all fun name => (p.findProc? name).any fun q =>
    (List.range q.code.size).all (partitionSite p reaches q)

/-- Only callers that can dispatch workers need to propagate exclusivity.
    The reader independently checks closure on every concrete call edge. -/
structure Partitions (p : Checked) (names : List String) where
  reaches : List String
  closed : dividedSites p names reaches = true

def divideFor (p : Checked) (name : String) (names : List String) : Except Failure (Partitions p names) := do
  let bodies := names.filterMap p.findProc?
  let seeds := (bodies.filter fun q => !(Parallel.gates q).isEmpty).map (·.decl.name)
  let edges := bodies.flatMap fun q => q.code.toList.filterMap fun
    | .step (.call child ..) .. => some (q.decl.name,child)
    | _ => none
  let reaches ← (dependents edges seeds).mapError fun why => ⟨name,none,why⟩
  if proof : dividedSites p names reaches then return ⟨reaches,proof⟩
  for q in bodies do
    if let some pc := (List.range q.code.size).find? (fun i => !partitionSite p reaches q i) then
      let reason := match q.code[pc]! with
        | .step (.call child ..) .. => s!"cannot establish exclusive input windows for '{child}'"
        | _ => "sibling windows lack separate incoming sources"
      throw ⟨q.decl.name,some pc,reason⟩
  throw ⟨name,none,"unresolved dispatch ancestors"⟩

def divide (c : Certificate source p name) := divideFor p name c.frame.names

theorem Partitions.site {pc : Nat} (cert : Partitions p names) (known : Registered p names q)
    (atPC : q.code[pc]? = some ins) : partitionSite p cert.reaches q pc := by
  obtain ⟨name,whereAt,resolved⟩ := known
  have member := List.all_eq_true.mp cert.closed name whereAt
  simp only [resolved,Option.any_some] at member
  exact List.all_eq_true.mp member pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp atPC).1)

end Vive.Core.Reference.Interleaving.Hosted
