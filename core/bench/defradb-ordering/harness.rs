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

type Candidate = unsafe extern "C" fn(*const u64, usize, *mut u64) -> bool;
#[cfg_attr(target_os = "linux", link(name = "dl"))]
extern "C" {
    fn dlopen(path: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
}

unsafe fn candidate(path: &str) -> Option<Candidate> {
    if path == "-" { return None; }
    let path = CString::new(path).unwrap();
    let handle = dlopen(path.as_ptr(), 2);
    assert!(!handle.is_null(), "{}", CStr::from_ptr(dlerror()).to_string_lossy());
    let symbol = dlsym(handle, c"vive_ordering".as_ptr());
    assert!(!symbol.is_null(), "{}", CStr::from_ptr(dlerror()).to_string_lossy());
    Some(std::mem::transmute::<*mut c_void, Candidate>(symbol))
}

fn call(f: Candidate, words: &[u64]) -> u64 {
    let mut result = u64::MAX;
    assert!(unsafe { f(words.as_ptr(), words.len(), &mut result) }, "Core returned error");
    result
}

fn code(pair: (bool, bool)) -> u64 {
    if pair.0 { 1 + u64::from(pair.1) } else { 0 }
}

fn packed(words: &[u64]) -> u64 {
    let m = words[0] as usize;
    if m == 0 || m > words[1] as usize { return 0; }
    let mut mismatches = 0;
    for i in 0..m {
        let order = 2 + 3 * i;
        let index = 2 + 3 * m + 2 * i;
        if words[order] != 1 || words[order + 1] != words[index] { return 0; }
        mismatches += usize::from(words[order + 2] != words[index + 1]);
    }
    if mismatches == 0 { 1 } else if mismatches == m { 2 } else { 0 }
}

struct Case { order: OrderBy, index: IndexDescription, words: Vec<u64> }

impl Case {
    fn from_words(words: Vec<u64>) -> Self {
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
        Self { order: OrderBy { conditions }, index: IndexDescription { fields }, words }
    }

    fn pack(&self) -> Vec<u64> {
        let mut symbols = HashMap::new();
        let mut words = vec![self.order.conditions.len() as u64, self.index.fields.len() as u64];
        for condition in &self.order.conditions {
            let mut first = 0;
            for (i, name) in condition.fields.iter().enumerate() {
                let next = symbols.len() as u64;
                let id = *symbols.entry(name.as_str()).or_insert(next);
                if i == 0 { first = id; }
            }
            words.extend([condition.fields.len() as u64, first,
                          u64::from(condition.direction == OrderDirection::Desc)]);
        }
        for field in &self.index.fields {
            let next = symbols.len() as u64;
            let id = *symbols.entry(field.name.as_str()).or_insert(next);
            words.extend([id, u64::from(field.descending)]);
        }
        words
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
    Case::from_words(words)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let candidate = unsafe { candidate(&args[2]) };
    if args[1] == "check" {
        let mut count = 0;
        for line in io::stdin().lock().lines() {
            let numbers: Vec<u64> = line.unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect();
            let expected = numbers[0];
            let case = Case::from_words(numbers[1..].to_vec());
            assert_eq!(code(can_be_ordered_by_index(&case.order, &case.index)), expected, "Rust case {count}");
            assert_eq!(packed(&case.words), expected, "packed case {count}");
            assert_eq!(packed(&case.pack()), expected, "packing case {count}");
            if let Some(f) = candidate {
                let before = case.words.clone();
                assert_eq!(call(f, &case.words), expected, "Vive case {count}");
                assert_eq!(case.words, before, "input modified at case {count}");
            }
            count += 1;
        }
        if let Some(f) = candidate {
            for words in [vec![], vec![1], vec![1, 1], vec![1, 1, 1, 0, 0]] {
                let before = words.clone();
                let mut result = u64::MAX;
                assert!(!unsafe { f(words.as_ptr(), words.len(), &mut result) });
                assert_eq!(result, u64::MAX, "error overwrote result");
                assert_eq!(words, before, "error modified input");
            }
            std::thread::scope(|scope| {
                for _ in 0..4 {
                    scope.spawn(move || {
                        let case = workload(16, "reverse");
                        for _ in 0..32 { assert_eq!(call(f, &case.words), 2); }
                    });
                }
            });
        }
        println!("{count} cases passed; Vive enabled: {}", candidate.is_some());
        return;
    }
    let f = candidate.expect("bench requires the Core library");
    let repeats: usize = args[3].parse().unwrap();
    let iterations: usize = args[4].parse().unwrap();
    let methods = ["rust-direct", "rust-packed", "vive-packed", "pack-only", "pack-and-vive"];
    for n in [1, 2, 4, 16, 64] {
        for kind in ["forward", "reverse", "reject-first", "reject-last"] {
            let case = workload(n, kind);
            let expected = code(can_be_ordered_by_index(&case.order, &case.index));
            assert_eq!(call(f, &case.words), expected);
            for _ in 0..1000 { black_box(call(f, black_box(&case.words))); }
            for repeat in 0..repeats {
                for offset in 0..methods.len() {
                    let method = methods[(offset + repeat) % methods.len()];
                    let start = Instant::now();
                    for _ in 0..iterations {
                        black_box(match method {
                            "rust-direct" => code(can_be_ordered_by_index(black_box(&case.order), black_box(&case.index))),
                            "rust-packed" => packed(black_box(&case.words)),
                            "vive-packed" => call(f, black_box(&case.words)),
                            "pack-only" => black_box(case.pack()).len() as u64,
                            "pack-and-vive" => call(f, black_box(&case.pack())),
                            _ => unreachable!(),
                        });
                    }
                    println!("{{\"fields\":{n},\"kind\":\"{kind}\",\"method\":\"{method}\",\"repeat\":{repeat},\"iterations\":{iterations},\"elapsed_ns\":{}}}", start.elapsed().as_nanos());
                }
            }
        }
    }
}
