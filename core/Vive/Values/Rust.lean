import Vive.RustControl
import Vive.Values.Optimize.LoadRunPlan
import Vive.Values.Optimize.EqualFields

/-! Safe Rust exports of checked, read-only word and byte procedures. -/
namespace Vive.Values.Rust

private def arg : Arg → String
  | .lit n => s!"{n}u64"
  | .reg i => s!"v{i}"

private def pred (f : Cmp) (a b : Arg) : String :=
  let sign := match f with | .eq => "==" | .lt => "<" | .le => "<="
  s!"{arg a} {sign} {arg b}"

private def binary (f : Bin) (a b : Arg) : String :=
  let x := arg a; let y := arg b
  match f with
  | .add => s!"{x}.wrapping_add({y})" | .sub => s!"{x}.wrapping_sub({y})"
  | .mul => s!"{x}.wrapping_mul({y})" | .xor => s!"{x} ^ {y}"
  | .band => s!"{x} & {y}" | .bor => s!"{x} | {y}"
  | .shl => s!"{x}.wrapping_shl({y} as u32)" | .shr => s!"{x}.wrapping_shr({y} as u32)"
  | .order => s!"u64::from({x} >= {y}) + u64::from({x} > {y})"
  | .ashr width => s!"({x} as i{width.bits}).wrapping_shr({y} as u32) as u64"

private def decoded (layout : ByteLayout) : String :=
  match layout with
  | .u8 => "u64::from(b[0])"
  | .u24le => "u64::from(u32::from_le_bytes([b[0], b[1], b[2], 0]))"
  | .u24be => "u64::from(u32::from_be_bytes([0, b[0], b[1], b[2]]))"
  | .u48le => "u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], 0, 0])"
  | .u48be => "u64::from_be_bytes([0, 0, b[0], b[1], b[2], b[3], b[4], b[5]])"
  | .u16le | .u16be | .u32le | .u32be | .u64le | .u64be =>
    let order := if layout.bigEndian then "be" else "le"
    s!"u64::from(u{layout.bytes*8}::from_{order}_bytes(*b))"

private def opCode (edge : Nat → Nat → String) (op : Op) (pc yes no : Nat) : Result String := do
  let next := fun msg => msg ++ " " ++ edge pc yes
  let branch := fun cond => "if " ++ cond ++ " { " ++ edge pc yes ++ " } " ++ edge pc no
  match op with
  | .set dst a => return next s!"v{dst} = {arg a};"
  | .bin f dst a b => return next s!"v{dst} = {binary f a b};"
  | .cmp f a b => return branch (pred f a b)
  | .select f dst a b x y =>
    return next (s!"v{dst} = if {pred f a b}" ++ " { " ++ arg x ++ " } else { " ++ arg y ++ " };")
  | .countZeros side dst a =>
    let count := match side with | .high => "leading_zeros" | .low => "trailing_zeros"
    return next s!"v{dst} = u64::from({arg a}.{count}());"
  | .move src dst => return next s!"v{dst} = v{src};"
  | .drop _ => return edge pc yes
  | .len dst view => return next s!"v{dst} = v{view}.len() as u64;"
  | .load dst view index =>
    let load := s!"v{view}.get({arg index} as usize)"
    return "if let Some(&value) = " ++ load ++ " { " ++ next s!"v{dst} = value;" ++ " } " ++ edge pc no
  | .byteLoad dst view index layout =>
    let load := s!"v{view}.get({arg index} as usize..).and_then(|s| s.first_chunk::<{layout.bytes}>())"
    return "if let Some(b) = " ++ load ++ " { " ++ next s!"v{dst} = {decoded layout};" ++ " } " ++ edge pc no
  | .divmod q rem a b =>
    let x := arg a; let y := arg b
    return "if " ++ y ++ " == 0 { " ++ edge pc no ++ " } " ++
      s!"let (q, r) = ({x} / {y}, {x} % {y}); " ++ next s!"v{q} = q; v{rem} = r;"
  | _ => throw "borrowed Rust export needs read-only byte and word operations"

/-- Compare checked slices directly. A partial view or limit follows the scalar edge. -/
private def equalSpan (edge : Nat → Nat → String) (plan : EqualFields.Plan p pc) (scalar : String) : String × List Nat :=
  let r := plan.loop.reads
  let mismatch := plan.loop.latch.onEqual.exits.less
  let same := plan.finish.test.stop
  let caps := (plan.loop.latch.bound.limits.erase plan.finish.limit).map fun cap => "end <= " ++ arg cap
  let range := "first as usize..end as usize"
  let views := s!"(v{r.left}.get({range}), v{r.right}.get({range}))"
  let cmp := s!"if let (Some(left), Some(right)) = {views}" ++ " {\nif left == right { " ++
    edge pc same ++ " } " ++ edge pc mismatch ++ "\n}"
  let cmp := if caps.isEmpty then cmp else "if " ++ String.intercalate " && " caps ++ " {\n" ++ cmp ++ "\n}"
  (s!"let (first, end) = (v{r.index}, {arg plan.finish.limit});\n" ++ cmp ++ "\n" ++ scalar,
    [same,mismatch])

private def tuple (xs : List String) : String := match xs with
  | [x] => x
  | _ => "(" ++ String.intercalate ", " xs ++ ")"

private def block (edge : Nat → Nat → String) (p : CheckedProc) (outs : List (Slot × Nat)) (pc : Nat) :
    Instr → Result (String × List Nat)
  | .jump dst => pure (edge pc dst,[dst])
  | .ret ok => pure (if ok then "return Some(" ++ tuple (outs.map fun (_,i) => s!"v{i}") ++ ");"
                     else "return None;",[])
  | .fault => throw "borrowed Rust export cannot lower a faulting instruction"
  | .step op yes no => do
    let scalar ← opCode edge op pc yes no
    let plan := match op with
      | .cmp .lt (.reg _) _ => EqualFields.find? p pc yes
      | .cmp .eq (.reg _) _ => EqualFields.find? p pc no
      | _ => none
    let (code,extra) := plan.elim (scalar,[]) fun scan => equalSpan edge scan scalar
    return (code,yes :: no :: extra)

def emit (program : Checked) (name : String) : Result String := do
  let some proc := program.findProc? name | throw s!"unknown value procedure '{name}'"
  let decl := proc.decl
  let outputs ← decl.hostEntryResults
  unless decl.locals.all (·.ty == .word) do throw "borrowed Rust export needs word locals"
  let formals ← decl.args.zipIdx.filterMapM fun (s,i) => do
    let ty ← match s.ty with
      | .word => pure "u64"
      | .bytes => pure "&'call [u8]"
      | .span => pure "&'call [u64]"
      | _ => throw "borrowed Rust export takes words and shared word or byte views"
    return if s.live then some s!"mut v{i}: {ty}" else none
  let locals := decl.slots.zipIdx.filterMap fun (s,i) =>
    if i < decl.args.length && s.live then none else some s!"let mut v{i}: u64 = 0;"
  let blocks edge := proc.code.toList.zipIdx.mapM fun (ins,i) => block edge proc outputs i ins
  let labelled ← blocks RustControl.edge
  let body ← match RustControl.emit (labelled.map Prod.snd) (labelled.map Prod.fst) with
    | .ok body => pure body
    | .error _ => do
      -- An irreducible graph can have an entry into the middle of a loop.
      let states ← blocks fun _ dst => s!"pc = {dst}; continue;"
      let arms := states.zipIdx.map fun ((code,_),i) => s!"{i} => " ++ "{ " ++ code ++ " }"
      pure ("let mut pc: usize = 0;\nloop { match pc {\n" ++ String.intercalate ",\n" arms ++
        ",\n_ => unreachable!(),\n} }")
  let guard := (LoadRuns.entryMinimum? proc).toList.map fun m =>
    s!"if v{m.source}.len() <= {LoadRuns.maximum m.group.reads}usize" ++ " { return None; }"
  return String.intercalate "\n" (["#[cfg(not(target_pointer_width = \"64\"))] compile_error!(\"requires 64-bit target\");",
    "#[allow(unused_assignments, unused_labels, unused_mut, unused_variables)]", "#[inline]",
    "pub fn evaluate<'call>(" ++ String.intercalate ", " formals ++ ") -> Option<" ++
      tuple (outputs.map fun _ => "u64") ++ "> {"] ++ locals ++ guard ++ [body,"}"])

end Vive.Values.Rust
