import Vive.Language

namespace Vive.Optimize.SilentReturns

open Language

abbrev Code (Op Cut : Type) := Array (Array (Instr Op Cut))
abbrev Point := Nat × Nat

def encode (image : Image Op Cut) : Code Op Cut := image.toArray.map List.toArray

def at? (code : Code Op Cut) (point : Point) : Option (Instr Op Cut) :=
  code[point.1]?.bind (·[point.2]?)

/-- A finite path to a return with no local or global effects. -/
inductive Path (code : Code Op Cut) : Point → Bool → Prop where
  | ret (source : at? code p = some (.ret b)) : Path code p b
  | jump (source : at? code p = some (.jump next)) (rest : Path code (p.1,next) b) : Path code p b
  | tail (source : at? code p = some (.tail callee)) (rest : Path code (callee,0) b) : Path code p b

private abbrev Answer (code : Code Op Cut) (p : Point) := Option { b : Bool // Path code p b }
private abbrev Memo (code : Code Op Cut) := Std.DHashMap Point (Answer code)

private structure Link (code : Code Op Cut) where
  source : Point
  target : Point
  extend : ∀ {b}, Path code target b → Path code source b

/-- Visit each point once. Pending cells stop cycles, and the heap worklist
    propagates the terminal answer without consuming the compiler's call stack. -/
private def resolve (code : Code Op Cut) (start : Point) (initial : Memo code) : Memo code := Id.run do
  let mut memo := initial
  let mut trail : List (Link code) := []
  let mut point := start
  while !(memo.contains point) do
    let here := point
    memo := memo.insert here none
    match h : at? code here with
    | some (.ret b) =>
      memo := memo.insert here (some ⟨b,.ret h⟩)
      break
    | some (.jump next) =>
      let target := (here.1,next)
      trail := ⟨here,target,fun rest => .jump h rest⟩ :: trail
      point := target
    | some (.tail callee) =>
      let target := (callee,0)
      trail := ⟨here,target,fun rest => .tail h rest⟩ :: trail
      point := target
    | _ => break
  for link in trail do
    let answer := (memo.get? link.target).join
    memo := memo.insert link.source (answer.map fun v => ⟨v.val,link.extend v.property⟩)
  return memo

private def memoize (code : Code Op Cut) : Memo code := Id.run do
  let mut memo : Memo code := {}
  for id in [:code.size] do
    match at? code (id,0) with
    | some (.jump _) | some (.tail _) => memo := resolve code (id,0) memo
    | _ => pure ()
  return memo

private def entry (code : Code Op Cut) (memo : Memo code) (id : Nat) : Answer code (id,0) :=
  match h : at? code (id,0) with
  | some (.ret b) => some ⟨b,.ret h⟩
  | _ => (memo.get? (id,0)).join

def entries (image : Image Op Cut) : Array (Option Bool) :=
  let code := encode image
  let memo := memoize code
  Array.ofFn fun (i : Fin code.size) => (entry code memo i.val).map Subtype.val

/-- Every outcome published to codegen has a finite source path. -/
theorem entries_sound (id : Nat) (found : (entries image)[id]? = some (some b)) :
    Path (encode image) (id,0) b := by
  simp only [entries,Array.getElem?_ofFn] at found
  split at found
  · cases h : entry (encode image) (memoize (encode image)) id with
    | none => simp [h] at found
    | some v =>
      simp [h] at found
      exact found ▸ v.property
  · contradiction

private theorem at_fetch (image : Image Op Cut) (p : Point) :
    at? (encode image) p = fetch image p.1 p.2 := by
  simp [at?,encode,fetch,Option.bind_map,Function.comp_def]

/-- Any schedule of the certified length reaches the same result with the
    original child frame and store. No primitive, branch choice or join runs. -/
theorem Path.runs {image : Image Op Cut} (path : Path (encode image) p b)
    (rt : Runtime X Op Cut E G) (x : X) (g : G) :
    ∃ n, ∀ turns : List (Turn E), turns.length = n →
      run rt image (.active p.1 p.2 x) g turns = some (.returned b x,g) := by
  induction path with
  | ret source =>
    refine ⟨1,?_⟩
    intro turns length
    cases turns with
    | nil => simp at length
    | cons first rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using length)
      subst rest
      rw [at_fetch] at source
      simp [run,step,source,dispatch]
  | jump source _ ih | tail source _ ih =>
    obtain ⟨n,done⟩ := ih
    refine ⟨n+1,?_⟩
    intro turns length
    cases turns with
    | nil => simp at length
    | cons first rest =>
      rw [at_fetch] at source
      simpa [run,step,source,dispatch] using done rest (by simpa using length)

end Vive.Optimize.SilentReturns
