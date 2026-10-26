struct DirectHost;
impl Host for DirectHost {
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
fn direct(order: &OrderBy, index: &IndexDescription) -> u64 {
    let (ok, value) = evaluate::<DirectHost>(order,index);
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
fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args[1] == "check" {
        let mut count = 0;
        for line in io::stdin().lock().lines() {
            let (expected,case) = read_case(&line.unwrap());
            assert_eq!(code(can_be_ordered_by_index(&case.order,&case.index)),expected);
            assert_eq!(rust_early(&case.order,&case.index),expected);
            assert_eq!(direct(&case.order,&case.index),expected);
            count+=1;
        }
        println!("{count} original-string cases passed for reference, optimized Rust, and generated Vive");
    } else {
        for n in [1,2,4,16,64] {
            for kind in ["forward","reverse","reject-first","reject-last","mixed-direction"] {
                if n==1 && kind=="mixed-direction" {continue;}
                let case=workload(n,kind);
                assert_eq!(direct(&case.order,&case.index),rust_early(&case.order,&case.index));
                for repeat in 0..7 {
                    for j in 0..3 {
                        let method=(j+repeat)%3;
                        let elapsed=match method {
                            0=>sample(2000000,||code(can_be_ordered_by_index(black_box(&case.order),black_box(&case.index)))),
                            1=>sample(2000000,||rust_early(black_box(&case.order),black_box(&case.index))),
                            _=>sample(2000000,||direct(black_box(&case.order),black_box(&case.index))),
                        };
                        println!("{n},{kind},{method},{repeat},{elapsed}");
                    }
                }
            }
        }
    }
}
