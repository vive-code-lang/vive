use std::collections::HashMap;
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::hint::black_box;
use std::io::{self, BufRead};
use std::time::Instant;

#[derive(PartialEq)]
enum OrderDirection { Asc, Desc }
struct OrderCondition { fields: Vec<String>, direction: OrderDirection }
pub struct OrderBy { conditions: Vec<OrderCondition> }
impl OrderBy { fn is_empty(&self) -> bool { self.conditions.is_empty() } }
struct IndexedField { name: String, descending: bool }
pub struct IndexDescription { fields: Vec<IndexedField> }

__RUST_HELPER__

type Candidate = unsafe extern "C" fn(*const u64, usize, *const u64, usize, *mut u64) -> bool;
#[cfg_attr(target_os = "linux", link(name = "dl"))]
unsafe extern "C" {
    fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
}

unsafe fn candidate(path: &str) -> Option<Candidate> {
    if path == "-" { return None; }
    let path = CString::new(path).unwrap();
    let handle = unsafe { dlopen(path.as_ptr(), 2) };
    assert!(!handle.is_null(), "{}", unsafe { CStr::from_ptr(dlerror()).to_string_lossy() });
    let symbol = unsafe { dlsym(handle, c"vive_ordering_borrowed".as_ptr()) };
    assert!(!symbol.is_null(), "{}", unsafe { CStr::from_ptr(dlerror()).to_string_lossy() });
    Some(unsafe { std::mem::transmute::<*mut c_void, Candidate>(symbol) })
}

fn code(pair: (bool, bool)) -> u64 {
    if pair.0 { 1 + u64::from(pair.1) } else { 0 }
}

fn compact(order: &[u64], index: &[u64]) -> u64 {
    if order.is_empty() || order.len() > index.len() { return 0; }
    let polarity = order[0] ^ index[0];
    if polarity > 1 { return 0; }
    for i in 1..order.len() {
        if order[i] ^ index[i] != polarity { return 0; }
    }
    polarity + 1
}

#[inline(never)]
unsafe extern "C" fn rust_cabi(order: *const u64, m: usize, index: *const u64,
                              n: usize, result: *mut u64) -> bool {
    let value = compact(unsafe { std::slice::from_raw_parts(order, m) },
                        unsafe { std::slice::from_raw_parts(index, n) });
    unsafe { result.write(value) };
    true
}

fn call(f: Candidate, order: &[u64], index: &[u64]) -> u64 {
    let mut result = u64::MAX;
    assert!(unsafe { f(order.as_ptr(), order.len(), index.as_ptr(), index.len(), &mut result) });
    result
}

struct Case { order: OrderBy, index: IndexDescription }
struct Schema<'a> { symbols: HashMap<&'a str, u64>, tokens: Vec<u64> }

impl<'a> Schema<'a> {
    fn new(index: &'a IndexDescription) -> Self {
        let mut symbols = HashMap::new();
        let tokens = index.fields.iter().map(|field| {
            let next = symbols.len() as u64;
            let symbol = *symbols.entry(field.name.as_str()).or_insert(next);
            (symbol << 2) | u64::from(field.descending)
        }).collect();
        Self { symbols, tokens }
    }

    fn order(&self, order: &OrderBy) -> Vec<u64> {
        order.conditions.iter().map(|condition| {
            // Unknown names can never match an indexed field in this schema.
            let symbol = condition.fields.first()
                .and_then(|name| self.symbols.get(name.as_str())).copied()
                .unwrap_or(u64::MAX >> 2);
            (symbol << 2) | (u64::from(condition.fields.len() != 1) << 1)
                | u64::from(condition.direction == OrderDirection::Desc)
        }).collect()
    }
}

impl Case {
    fn from_words(words: &[u64]) -> Self {
        let m = words[0] as usize;
        let n = words[1] as usize;
        let conditions = (0..m).map(|i| {
            let row = 2 + 3 * i;
            OrderCondition {
                fields: (0..words[row]).map(|k| format!("field_{}", words[row + 1] + k)).collect(),
                direction: if words[row + 2] == 1 { OrderDirection::Desc } else { OrderDirection::Asc },
            }
        }).collect();
        let fields = (0..n).map(|i| {
            let row = 2 + 3 * m + 2 * i;
            IndexedField { name: format!("field_{}", words[row]), descending: words[row + 1] == 1 }
        }).collect();
        Self { order: OrderBy { conditions }, index: IndexDescription { fields } }
    }
}

fn workload(n: usize, kind: &str) -> Case {
    let mut words = vec![n as u64, n as u64];
    for i in 0..n {
        let direction = u64::from(i % 2 == 1);
        words.extend([1, i as u64, if kind == "reverse" { 1 - direction } else { direction }]);
    }
    for i in 0..n { words.extend([i as u64, u64::from(i % 2 == 1)]); }
    if kind == "reject-first" { words[3] = u64::MAX; }
    if kind == "reject-last" { words[2 + 3 * (n - 1) + 1] = u64::MAX; }
    if kind == "mixed-direction" { words[2 + 3 * (n / 2) + 2] ^= 1; }
    Case::from_words(&words)
}

fn verify(case: &Case, expected: u64, candidate: Option<Candidate>) {
    let schema = Schema::new(&case.index);
    let order = schema.order(&case.order);
    assert_eq!(code(can_be_ordered_by_index(&case.order, &case.index)), expected);
    assert_eq!(compact(&order, &schema.tokens), expected);
    assert_eq!(call(rust_cabi, &order, &schema.tokens), expected);
    if let Some(f) = candidate {
        let before_order = order.clone();
        let before_index = schema.tokens.clone();
        assert_eq!(call(f, &order, &schema.tokens), expected);
        assert_eq!(order, before_order);
        assert_eq!(schema.tokens, before_index);
    }
}

#[inline(always)]
fn sample(iterations: usize, mut run: impl FnMut() -> u64) -> u128 {
    let start = Instant::now();
    for _ in 0..iterations { black_box(run()); }
    start.elapsed().as_nanos()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let candidate = unsafe { candidate(&args[2]) };
    if args[1] == "check" {
        let mut count = 0;
        for line in io::stdin().lock().lines() {
            let numbers: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
            verify(&Case::from_words(&numbers[1..]), numbers[0], candidate);
            count += 1;
        }
        if let Some(f) = candidate {
            std::thread::scope(|scope| {
                for _ in 0..4 {
                    scope.spawn(move || {
                        let case = workload(16, "reverse");
                        for _ in 0..1000 { verify(&case, 2, Some(f)); }
                    });
                }
            });
        }
        println!("{count} cases passed; borrowed Vive enabled: {}", candidate.is_some());
        return;
    }
    let f = candidate.expect("bench requires a borrowed Core export");
    let cabi: Candidate = black_box(rust_cabi);
    let repeats: usize = args[3].parse().unwrap();
    let iterations: usize = args[4].parse().unwrap();
    let methods = ["rust-direct", "rust-compact", "rust-compact-cabi", "vive-borrowed",
                   "prepare-order", "prepare-order-and-vive", "prepare-all-and-vive"];
    for n in [1, 2, 4, 16, 64] {
        for kind in ["forward", "reverse", "reject-first", "reject-last", "mixed-direction"] {
            if n == 1 && kind == "mixed-direction" { continue; }
            let case = workload(n, kind);
            let expected = code(can_be_ordered_by_index(&case.order, &case.index));
            verify(&case, expected, Some(f));
            let schema = Schema::new(&case.index);
            let order = schema.order(&case.order);
            for _ in 0..1000 { black_box(call(f, black_box(&order), black_box(&schema.tokens))); }
            for repeat in 0..repeats {
                for offset in 0..methods.len() {
                    let method = methods[(offset + repeat) % methods.len()];
                    let elapsed = match method {
                            "rust-direct" => sample(iterations, || code(can_be_ordered_by_index(black_box(&case.order), black_box(&case.index)))),
                            "rust-compact" => sample(iterations, || compact(black_box(&order), black_box(&schema.tokens))),
                            "rust-compact-cabi" => sample(iterations, || call(cabi, black_box(&order), black_box(&schema.tokens))),
                            "vive-borrowed" => sample(iterations, || call(f, black_box(&order), black_box(&schema.tokens))),
                            "prepare-order" => sample(iterations, || black_box(schema.order(black_box(&case.order))).len() as u64),
                            "prepare-order-and-vive" => sample(iterations, || call(f, &schema.order(black_box(&case.order)), black_box(&schema.tokens))),
                            "prepare-all-and-vive" => sample(iterations, || {
                                let prepared = Schema::new(black_box(&case.index));
                                call(f, &prepared.order(black_box(&case.order)), &prepared.tokens)
                            }),
                            _ => unreachable!(),
                    };
                    println!("{{\"fields\":{n},\"kind\":\"{kind}\",\"method\":\"{method}\",\"repeat\":{repeat},\"iterations\":{iterations},\"elapsed_ns\":{elapsed}}}");
                }
            }
        }
    }
}
