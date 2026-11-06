struct DirectHost<const SHORT: bool>;
impl<const SHORT: bool> Host for DirectHost<SHORT> {
    const INLINE_TEXT: bool = SHORT;
    type Order = OrderBy;
    type Condition = OrderCondition;
    type Index = IndexDescription;
    type IndexField = IndexedField;
    #[inline(always)] fn order_conditions(x: &OrderBy) -> &[OrderCondition] { &x.conditions }
    #[inline(always)] fn condition_fields(x: &OrderCondition) -> &[String] { &x.fields }
    #[inline(always)] fn condition_desc(x: &OrderCondition) -> bool { x.direction == OrderDirection::Desc }
    #[inline(always)] fn index_fields(x: &IndexDescription) -> &[IndexedField] { &x.fields }
    #[inline(always)] fn indexfield_name(x: &IndexedField) -> &str { &x.name }
    #[inline(always)] fn indexfield_desc(x: &IndexedField) -> bool { x.descending }
}

// Independent optimized Rust control; it never serves as candidate or fallback.
fn rust_early(order: &OrderBy, index: &IndexDescription) -> u64 {
    if order.conditions.is_empty() || order.conditions.len() > index.fields.len() { return 0; }
    let polarity = (order.conditions[0].direction == OrderDirection::Desc) ^ index.fields[0].descending;
    for (a,b) in order.conditions.iter().zip(&index.fields) {
        if a.fields.len() != 1 || a.fields[0] != b.name ||
            ((a.direction == OrderDirection::Desc) ^ b.descending) != polarity { return 0; }
    }
    1 + u64::from(polarity)
}
fn direct<const SHORT: bool>(order: &OrderBy, index: &IndexDescription) -> u64 {
    let (ok, value) = evaluate::<DirectHost<SHORT>>(order,index);
    assert!(ok);
    value
}
fn unhex(text: &str) -> String {
    let bytes: Vec<_> = text.as_bytes()[1..].chunks_exact(2).map(|p| {
        u8::from_str_radix(std::str::from_utf8(p).unwrap(),16).unwrap()
    }).collect();
    String::from_utf8(bytes).unwrap()
}
fn read_case(line: &str) -> (u64,Case) {
    let mut words = line.split_whitespace();
    let expected = words.next().unwrap().parse().unwrap();
    let m: usize = words.next().unwrap().parse().unwrap();
    let n: usize = words.next().unwrap().parse().unwrap();
    let conditions = (0..m).map(|_| {
        let size: usize = words.next().unwrap().parse().unwrap();
        let desc = words.next().unwrap() == "1";
        let fields = (0..size).map(|_| unhex(words.next().unwrap())).collect();
        OrderCondition { fields, direction: if desc { OrderDirection::Desc } else { OrderDirection::Asc } }
    }).collect();
    let fields = (0..n).map(|_| {
        let descending = words.next().unwrap() == "1";
        IndexedField { name: unhex(words.next().unwrap()), descending }
    }).collect();
    assert!(words.next().is_none());
    (expected,Case { order:OrderBy{conditions},index:IndexDescription{fields} })
}
fn check(case: &Case, expected: u64) {
    let (q, index) = (&case.order, &case.index);
    assert_eq!(code(can_be_ordered_by_index(q, index)), expected);
    assert_eq!(rust_early(q, index), expected);
    assert_eq!(direct::<false>(q, index), expected);
    assert_eq!(direct::<true>(q, index), expected);
    let schema = Schema::new(index);
    assert_eq!(keys::evaluate(&schema.order(q), &schema.tokens), (true, expected));
}

fn clock(case: &Case, n: usize, kind: &str, repeats: usize, calls: usize) {
    let (q, index) = (&case.order, &case.index);
    let schema = Schema::new(index);
    let order = schema.order(q);
    let short = index.fields.iter().all(|f| f.name.len() <= INLINE_TEXT_BYTES);
    check(case, code(can_be_ordered_by_index(q, index)));
    for repeat in 0..repeats {
        for offset in 0..6 {
            let method = (offset + repeat) % 6;
            let elapsed = match method {
                0 => sample(calls, || code(can_be_ordered_by_index(black_box(q), black_box(index)))),
                1 => sample(calls, || rust_early(black_box(q), black_box(index))),
                2 => sample(calls, || direct::<false>(black_box(q), black_box(index))),
                3 => if short { sample(calls, || direct::<true>(black_box(q), black_box(index))) }
                     else { sample(calls, || direct::<false>(black_box(q), black_box(index))) },
                4 => sample(calls, || keys::evaluate(black_box(&order), black_box(&schema.tokens)).1),
                _ => sample(calls, || keys::evaluate(&black_box(&schema).order(black_box(q)), &schema.tokens).1),
            };
            println!("{n},{kind},{method},{repeat},{elapsed}");
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args[1] == "check" {
        let mut count = 0;
        for line in io::stdin().lock().lines() {
            let (expected, case) = read_case(&line.unwrap());
            check(&case, expected);
            count += 1;
        }
        println!("{count} original-string cases passed for the Rust controls, both text policies, and bound keys");
        return;
    }
    let repeats = args[2].parse().unwrap();
    let calls = args[3].parse().unwrap();
    for n in [1, 2, 4, 16, 64] {
        for kind in ["forward", "reverse", "reject-first", "reject-last", "mixed-direction"] {
            if n == 1 && kind == "mixed-direction" { continue; }
            let mut case = workload(n, kind);
            clock(&case, n, kind, repeats, calls);
            if n == 16 && matches!(kind, "forward" | "mixed-direction" | "reject-last") {
                let suffix = "/long/\\0field".repeat(6);
                for f in &mut case.index.fields { f.name.push_str(&suffix); }
                for c in &mut case.order.conditions {
                    for f in &mut c.fields { f.push_str(&suffix); }
                }
                clock(&case, n, &format!("long-{kind}"), repeats, calls);
            }
        }
    }
}
