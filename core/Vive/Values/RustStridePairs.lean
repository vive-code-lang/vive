import Vive.Values.Optimize.GuardedStrides

namespace Vive.Values.RustStridePairs

/-- The exporter returns the last complete scalar prefix, including the
    endpoint values visible when control returns to the original header. -/
def helper := r#"#[derive(Clone, Copy)]
struct StrideRun {
    at: u64,
    width: u64,
    count: u64,
    step: u64,
}
#[inline]
fn below<const STRICT: bool>(x: u64, bound: u64) -> bool {
    if STRICT { x < bound } else { x <= bound }
}
#[inline]
fn stride_last(run: StrideRun) -> Option<u64> {
    run.at.checked_add((run.count - 1).checked_mul(run.step)?)
}
// A positive gap is the smallest possible distance to a head on the other
// grid. The two widths tell whether both scalar endpoint guards always pass.
#[inline]
fn stride_separated<const L: bool, const R: bool, const TERMINAL: bool>(left: StrideRun, right: StrideRun) -> bool {
    fn apart<const L: bool, const R: bool>(a: StrideRun, b: StrideRun, unit: u64, gap: u64) -> bool {
        gap != 0 && below::<L>(a.width, gap) && below::<R>(b.width, unit - gap)
    }
    let few = left.count.min(right.count);
    if few <= 8 { return false; }
    let steps = left.step | right.step;
    let unit = steps & steps.wrapping_neg();
    if unit == 0 { return false; }
    // This divisor also divides 2^64. Advancing either word preserves its
    // residue even when its cursor crosses the end of the word range.
    let gap = right.at.wrapping_sub(left.at) & (unit - 1);
    if apart::<L,R>(left, right, unit, gap) { return true; }
    if few < 24 || left.step == right.step || left.step.min(right.step) == 0 { return false; }
    let first_left = left.at <= right.at;
    if first_left && !below::<L>(left.at.wrapping_add(left.width), right.at) ||
        !first_left && !below::<R>(right.at.wrapping_add(right.width), left.at) { return false; }
    let (mut unit, mut divisor) = (left.step, right.step);
    while divisor != 0 {
        let rem = unit % divisor;
        unit = divisor;
        divisor = rem;
    }
    let rem = left.at.abs_diff(right.at) % unit;
    if rem == 0 { return false; }
    let gap = if first_left { rem } else { unit - rem };
    apart::<L,R>(left, right, unit, gap) &&
        (!TERMINAL || stride_last(left).is_some() && stride_last(right).is_some())
}
"#

/-- Full-state loops alone need to construct and replay the finite prefix. -/
def prefixHelper := r#"struct StrideFinish {
    at: u64,
    count: u64,
    end: u64,
}
#[inline]
fn stride_prefix(left: StrideRun, right: StrideRun, left_end: u64, right_end: u64) -> Option<(StrideFinish, StrideFinish, bool)> {
    // Consume exactly the starts before the first exhausting head. At least
    // one head stays live on each side, so the scalar exit executes normally.
    fn until(run: StrideRun, last: u64, cut: u64, previous_end: u64) -> StrideFinish {
        let turns = if last == cut { run.count - 1 }
            else if run.at < cut { 1 + (cut - 1 - run.at) / run.step }
            else { 0 };
        let at = run.at + turns * run.step;
        let end = if turns == 0 { previous_end } else { (at - run.step).wrapping_add(run.width) };
        StrideFinish { at, count: run.count - turns, end }
    }
    if left.step.min(right.step) == 0 { return None; }
    let al = stride_last(left)?;
    let bl = stride_last(right)?;
    let cut = al.min(bl);
    let a = until(left, al, cut, left_end);
    let b = until(right, bl, cut, right_end);
    let last_left = a.count != left.count && (b.count == right.count || a.at - left.step > b.at - right.step);
    Some((a, b, last_left))
}

"#

private def run (p : GuardedStrides.Plan) (arg : Arg → String) :=
  "StrideRun { " ++ s!"at: v{p.cursor}, width: {arg p.width}, count: v{p.remaining}, step: {arg p.stride}" ++ " }"

def enter (p : GuardedStrides.Pair) (arg : Arg → String) (terminal : Option String) : String :=
  let l := p.left; let r := p.right
  let ends := if l.endpoint == r.endpoint then
    s!"v{l.endpoint} = if last_left " ++ "{ a.end } else { b.end };"
    else s!"v{l.endpoint} = a.end; v{r.endpoint} = b.end;"
  let flags := s!"{l.endStrict}, {r.endStrict}"
  let separated := fun (direct : String) => s!"stride_separated::<{flags}, {direct}>(left, right)"
  let advance := match terminal with
    | some finish => s!"if {separated "true"}" ++ " { " ++ finish ++ " }"
    | none => String.intercalate "\n" [
        s!"if {separated "false"}" ++ " {",
        s!"if let Some((a, b, last_left)) = stride_prefix(left, right, v{l.endpoint}, v{r.endpoint})" ++ " {",
        s!"v{l.cursor} = a.at; v{r.cursor} = b.at; v{l.remaining} = a.count; v{r.remaining} = b.count;",
        ends, "}", "}"]
  String.intercalate "\n" ["{", s!"let left = {run l arg};", s!"let right = {run r arg};", advance, "}", ""]

end Vive.Values.RustStridePairs
