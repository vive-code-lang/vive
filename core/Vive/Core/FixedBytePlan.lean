import Vive.Core.Optimize.FixedByteFacts

/-! Solve byte-view facts over an admitted graph and expose certified load decisions. -/
namespace Vive.Core.FixedBytes

def edges (p : CheckedProc) (view pc : Nat) (f : Facts) : List (Nat × Facts) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,f)]
  | some (.step op yes no) => [(yes,transfer view op true f),(no,transfer view op false f)]
  | _ => []

structure Certificate (p : CheckedProc) where
  view : Nat
  table : Array (Option Facts)
  closed : Analysis.forward p.code.size {} intersect (edges p view) = some table

def Certificate.admits (c : Certificate p) (pc view stop : Nat) : Bool :=
  view == c.view && (c.table[pc]?).join.any (stop ≤ ·.minimum)

def Certificate.admitsIndex (c : Certificate p) (pc view i width : Nat) : Bool :=
  view == c.view && (c.table[pc]?).join.any fun f => (f.room.lookup i).any (width ≤ ·)

abbrev Plan (p : CheckedProc) := List (Certificate p)

def Plan.admits (plan : Plan p) (pc view stop : Nat) : Bool :=
  plan.any (·.admits pc view stop)

def Plan.admitsIndex (plan : Plan p) (pc view i width : Nat) : Bool :=
  plan.any (·.admitsIndex pc view i width)

/-- Only subtracting a literal can establish a positive margin for a register.
    Ordinary fixed offsets use the same table. -/
def analyze (p : CheckedProc) : Plan p := Id.run do
  let mut measured : Std.HashSet Nat := {}
  let mut uses : Std.HashMap Nat (List (Nat × Arg × Nat)) := {}
  let mut literalTest := false
  let mut subtract := false
  let mut possible : Std.HashSet Nat := {}
  for pc in [:p.code.size] do
    match p.code[pc]! with
    | .step (.openWindow view _ _ _) .. =>
      measured := measured.insert view
      literalTest := true
    | .step (.len _ view) .. => measured := measured.insert view
    | .step (.cmp _ (.reg _) (.lit _)) .. | .step (.cmp _ (.lit _) (.reg _)) .. => literalTest := true
    | .step (.bin .sub d (.reg _) (.lit k)) .. =>
      possible := possible.insert d
      if k != 0 then subtract := true
    | .step (.set d (.reg _)) .. => possible := possible.insert d
    | .step (.byteLoad _ view i layout) .. | .step (.byteStore view i _ layout) .. =>
      uses := uses.alter view fun prior => (pc,i,layout.bytes) :: prior.getD []
    | _ => pure ()
  if !literalTest then return []
  let mut plans := []
  for (view,accesses) in uses.toList do
    let canBenefit := accesses.any fun (_,i,_) => match i with
      | .lit _ => true
      | .reg j => subtract && possible.contains j
    if measured.contains view && canBenefit then
      match closed : Analysis.forward p.code.size {} intersect (edges p view) with
      | some table =>
        let c : Certificate p := ⟨view,table,closed⟩
        let used := accesses.any fun (pc,i,width) => match i with
          | .lit k => c.admits pc view (k.toNat+width)
          | .reg j => c.admitsIndex pc view j width
        if used then plans := c :: plans
      | none => pure ()
  return plans

end Vive.Core.FixedBytes
