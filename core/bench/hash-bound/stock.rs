use std::borrow::Borrow;
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hash, Hasher};

struct Builder<const COLLIDE: bool> {
    salt: Box<[u64; 2]>,
    builds: Cell<u64>,
}

struct State<const COLLIDE: bool> { h: u64, factor: u64 }
impl<const COLLIDE: bool> Hasher for State<COLLIDE> {
    fn write(&mut self, bytes: &[u8]) {
        for &x in bytes {
            self.h = (self.h ^ u64::from(x)).rotate_left(9).wrapping_mul(self.factor);
        }
    }
    fn finish(&self) -> u64 { if COLLIDE { 31 } else { self.h } }
}

impl<const COLLIDE: bool> BuildHasher for Builder<COLLIDE> {
    type Hasher = State<COLLIDE>;
    fn build_hasher(&self) -> Self::Hasher {
        self.builds.set(self.builds.get() + 1);
        State { h: self.salt[0], factor: self.salt[1] }
    }
}

struct Key { id: u64, generation: u64 }
impl Borrow<u64> for Key { fn borrow(&self) -> &u64 { &self.id } }
impl PartialEq for Key { fn eq(&self, other: &Self) -> bool { self.id == other.id } }
impl Eq for Key {}
impl Hash for Key { fn hash<H: Hasher>(&self, state: &mut H) { self.id.hash(state); } }

fn build<const C: bool>(seed: u64) -> Builder<C> {
    Builder { salt: Box::new([seed, 0x100000001b3]), builds: Cell::new(0) }
}

fn case<const C: bool>(cap: usize, reserve: bool, n: u64, seed: u64) -> (u64, u64) {
    let mb = build::<C>(seed);
    let sb = build::<C>(seed);
    let (map_identity, set_identity) = (mb.salt.as_ptr(), sb.salt.as_ptr());
    let mut map = if reserve { HashMap::with_capacity_and_hasher(cap, mb) } else { HashMap::with_hasher(mb) };
    let mut set = if reserve { HashSet::with_capacity_and_hasher(cap, sb) } else { HashSet::with_hasher(sb) };
    if reserve { assert!(map.capacity() >= cap && set.capacity() >= cap); }
    assert_eq!(map.hasher().salt.as_ptr(), map_identity);
    assert_eq!(set.hasher().salt.as_ptr(), set_identity);
    for i in 0..n {
        let k = 31*i+7;
        let key = |generation| Key { id:k, generation };
        assert_eq!(map.insert(key(0), i), None);
        assert!(set.insert(key(0)));
        assert_eq!(map.insert(key(1), i+100), Some(i));
        assert!(!set.insert(key(1)));
        let (stored, &v) = map.get_key_value(&k).unwrap();
        assert_eq!((stored.generation, v, set.get(&k).unwrap().generation), (0,i+100,0));
    }
    let mut hasher = map.hasher().build_hasher();
    23u64.hash(&mut hasher);
    let fingerprint=hasher.finish();
    if C { assert_eq!(fingerprint,31); }
    assert_eq!(map.hasher().salt.as_ptr(), map_identity);
    assert_eq!(set.hasher().salt.as_ptr(), set_identity);
    if n>0 { assert!(map.hasher().builds.get()>1 && set.hasher().builds.get()>0); }
    for i in 0..n {
        let k = 31*i+7;
        let (stored,v) = map.remove_entry(&k).unwrap();
        assert_eq!((stored.generation,v,set.take(&k).unwrap().generation), (0,i+100,0));
    }
    (fingerprint, map.hasher().builds.get()+set.hasher().builds.get())
}

fn stock_coverage() {
    let mut histories=0;
    let mut hashes=0;
    for cap in [0,1,17,64] {
        for reserve in [false,true] {
            for n in [0,1,8,37] {
                let (one,a)=case::<false>(cap,reserve,n,17);
                let (two,b)=case::<false>(cap,reserve,n,23);
                let (_,c)=case::<true>(cap,reserve,n,17);
                assert_ne!(one,two);
                histories+=3;
                hashes+=a+b+c;
            }
        }
    }
    println!("{histories} paired map/set histories, {hashes} fresh user-defined hashers");
}


fn map_history<const C:bool>(n:u64,seed:u64,cap:usize,reserve:bool) -> u64 {
    use std::collections::hash_map::Entry;
    let b=build::<C>(seed);
    let identity=b.salt.as_ptr();
    let mut map=if reserve { HashMap::with_capacity_and_hasher(cap,b) } else { HashMap::with_hasher(b) };
    let mut h:u64=7;
    for i in 0..n {
        let k=31*i+7;
        assert!(map.insert(k,Box::new(i+100)).is_none());
        let offered=Box::new(i+200);
        if let Entry::Vacant(_) = map.entry(k) { panic!("duplicate missing"); }
        h=h.wrapping_mul(33).wrapping_add(*offered);
    }
    map.reserve(n as usize+37);
    for i in 0..n {
        let k=31*i+7;
        h=h.wrapping_mul(33).wrapping_add(**map.get(&k).unwrap());
        h=h.wrapping_mul(33).wrapping_add(*map.remove(&k).unwrap());
    }
    assert_eq!(map.hasher().salt.as_ptr(),identity);
    h.wrapping_mul(33).wrapping_add(map.hasher().hash_one(23u64))
}

fn set_history<const C:bool>(n:u64,seed:u64,cap:usize,reserve:bool) -> u64 {
    let b=build::<C>(seed);
    let identity=b.salt.as_ptr();
    let mut set=if reserve { HashSet::with_capacity_and_hasher(cap,b) } else { HashSet::with_hasher(b) };
    let mut h=7u64;
    for i in 0..n {
        let key=31*i+7;
        assert!(set.insert(key));
        assert!(!set.insert(key));
    }
    set.reserve(n as usize+37);
    for i in 0..n {
        let key=31*i+7;
        h=h.wrapping_mul(33).wrapping_add(*set.get(&key).unwrap());
        h=h.wrapping_mul(33).wrapping_add(set.take(&key).unwrap());
    }
    assert_eq!(set.hasher().salt.as_ptr(),identity);
    h.wrapping_mul(33).wrapping_add(set.hasher().hash_one(23u64))
}

// Use the same scalar call boundary as the checked native program. The
// driver owns the output word and brackets this call when profiling.
#[no_mangle]
pub extern "C" fn stock_history(mode:u64,n:u64,seed:u64,cap:usize,reserve:u64,result:&mut u64) -> bool {
    *result=match mode {
        0=>map_history::<false>(n,seed,cap,reserve!=0),
        1=>map_history::<true>(n,seed,cap,reserve!=0),
        2=>set_history::<false>(n,seed,cap,reserve!=0),
        3=>set_history::<true>(n,seed,cap,reserve!=0),
        _=>return false,
    };
    true
}

fn simultaneous_history(n:u64,seeda:u64,seedb:u64,cap:usize) -> u64 {
    let (ab,bb)=(build::<false>(seeda),build::<true>(seedb));
    let (aa,ba)=(ab.salt.as_ptr(),bb.salt.as_ptr());
    let mut a=HashMap::with_capacity_and_hasher(cap,ab);
    let mut b=HashMap::with_capacity_and_hasher(cap,bb);
    let mut h=7u64;
    for i in 0..n {
        let k=31*i+7;
        assert!(a.insert(k,i+11).is_none() && b.insert(k,i+71).is_none());
    }
    a.reserve(n as usize+37);b.reserve(n as usize+37);
    for i in 0..n {
        let k=31*i+7;
        for v in [a[&k],b[&k],a.remove(&k).unwrap(),b.remove(&k).unwrap()] {
            h=h.wrapping_mul(33).wrapping_add(v);
        }
    }
    assert_eq!((a.hasher().salt.as_ptr(),b.hasher().salt.as_ptr()),(aa,ba));
    for v in [a.hasher().hash_one(23u64),b.hasher().hash_one(23u64)] {
        h=h.wrapping_mul(33).wrapping_add(v);
    }
    h
}

fn constructor(set: bool, seed: u64, cap: usize) -> u64 {
    let builder = build::<false>(seed);
    let salt = builder.salt.as_ptr();
    if set {
        let keys = HashSet::<u64, _>::with_capacity_and_hasher(cap, builder);
        assert!(keys.capacity() >= cap);
        assert_eq!(keys.hasher().salt.as_ptr(), salt);
        keys.hasher().hash_one(cap as u64)
    } else {
        let map = HashMap::<u64, u64, _>::with_capacity_and_hasher(cap, builder);
        assert!(map.capacity() >= cap);
        assert_eq!(map.hasher().salt.as_ptr(), salt);
        map.hasher().hash_one(cap as u64)
    }
}

fn main() {
    use std::io::{self,BufRead};
    let mode = std::env::args().nth(1);
    if mode.as_deref()==Some("stock") { return stock_coverage(); }
    for line in io::stdin().lock().lines() {
        let fields=line.unwrap().split_whitespace().map(|x| x.parse::<u64>().unwrap()).collect::<Vec<_>>();
        if mode.as_deref()==Some("constructor") {
            let [set, seed, cap] = fields[..] else { panic!("invalid constructor history") };
            println!("{}", constructor(set != 0, seed, cap as usize));
            continue;
        }
        if mode.as_deref()==Some("dual") {
            let [n,a,b,cap]=fields[..] else {panic!("invalid dual history")};
            println!("{}",simultaneous_history(n,a,b,cap as usize));
            continue;
        }
        let [mode,n,seed,cap,reserve]=fields[..] else { panic!("invalid history") };
        let mut h=0;
        assert!(stock_history(mode,n,seed,cap as usize,reserve,&mut h));
        println!("{}",h);
    }
}
