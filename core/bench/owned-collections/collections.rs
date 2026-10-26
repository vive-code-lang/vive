use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hash, Hasher};

struct WordHash(u64);

impl Default for WordHash {
    fn default() -> Self {
        Self(14695981039346656037)
    }
}

impl Hasher for WordHash {
    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0 ^ word).wrapping_mul(1099511628211);
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn finish(&self) -> u64 {
        let h = (self.0 ^ (self.0 >> 30)).wrapping_mul(13787848793156543929);
        let h = (h ^ (h >> 27)).wrapping_mul(10723151780598845931);
        h ^ (h >> 31)
    }
}

#[derive(PartialEq, Eq)]
struct Key {
    group: u64,
    payload: Box<[u64]>,
}

impl Key {
    fn new(i: u64) -> Self {
        Self { group: i >> 3, payload: Box::new([i & 1, (i >> 1) & 3]) }
    }
}

impl Hash for Key {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(self.group);
        h.write_u64(self.payload.len() as u64);
        for &word in self.payload.iter() {
            h.write_u64(word);
        }
    }
}

struct Value {
    tag: u64,
    payload: Box<[u64]>,
}

impl Value {
    fn new(i: u64, revision: u64) -> Self {
        Self {
            tag: i.wrapping_add(1000 + revision),
            payload: Box::new([i ^ (90 + revision), i.wrapping_add(17 + revision)]),
        }
    }
}

fn fold(d: u64, word: u64) -> u64 {
    d.wrapping_mul(33).wrapping_add(word)
}

fn fold_record(d: u64, tag: u64, payload: &[u64]) -> u64 {
    fold(fold(fold(d, tag), payload[0]), payload[1])
}

#[no_mangle]
pub extern "C" fn run_deque(n: u64, _reserved: u64, out: &mut u64) -> bool {
    let mut deque = VecDeque::with_capacity(4);
    for i in 0..n {
        deque.push_back(Value::new(i, 0));
    }
    let mut d = 0;
    for _ in 0..n / 2 {
        let value = deque.pop_front().unwrap();
        d = fold_record(d, value.tag, &value.payload);
    }
    for j in 0..n {
        let value = Value::new(n.wrapping_add(j), 0);
        if j % 2 == 0 { deque.push_front(value) } else { deque.push_back(value) }
    }
    for j in 0..n {
        let value = if j % 2 == 0 { deque.pop_back() } else { deque.pop_front() }.unwrap();
        d = fold_record(d, value.tag, &value.payload);
    }
    *out = d;
    true
}

type TableHash = BuildHasherDefault<WordHash>;

#[no_mangle]
pub extern "C" fn run_map(n: u64, reserved: u64, out: &mut u64) -> bool {
    let capacity = if reserved != 0 { n as usize } else { 0 };
    let mut map = HashMap::with_capacity_and_hasher(capacity, TableHash::default());
    for i in 0..n {
        map.insert(Key::new(i), Value::new(i, 0));
    }
    for i in (0..n).step_by(2) {
        map.insert(Key::new(i), Value::new(i, 1));
    }
    let mut d = 0;
    for i in 0..=n {
        d = fold(d, u64::from(map.contains_key(&Key::new(i))));
    }
    for i in (0..n).step_by(2) {
        let value = map.remove(&Key::new(i)).unwrap();
        d = fold_record(d, value.tag, &value.payload);
    }
    *out = d;
    true
}

#[no_mangle]
pub extern "C" fn run_set(n: u64, reserved: u64, out: &mut u64) -> bool {
    let capacity = if reserved != 0 { n as usize } else { 0 };
    let mut set = HashSet::with_capacity_and_hasher(capacity, TableHash::default());
    for i in 0..n {
        set.insert(Key::new(i));
    }
    for i in (0..n).step_by(2) {
        set.insert(Key::new(i));
    }
    let mut d = 0;
    for i in 0..=n {
        d = fold(d, u64::from(set.contains(&Key::new(i))));
    }
    for i in (0..n).step_by(2) {
        let key = set.take(&Key::new(i)).unwrap();
        d = fold_record(d, key.group, &key.payload);
    }
    *out = d;
    true
}
