use std::collections::hash_map::Entry;
use std::collections::{HashMap,HashSet};
use std::hash::{BuildHasher,Hash,Hasher};
use std::io::{self,BufRead};

struct Key(Box<[u64;2]>);
impl Key { fn new(x:u64)->Self { Self(Box::new([x,x^90])) } }
impl PartialEq for Key {fn eq(&self,other:&Self)->bool {self.0==other.0}}
impl Eq for Key {}
impl Hash for Key {fn hash<H:Hasher>(&self,h:&mut H) {for w in self.0.iter(){w.hash(h);}}}
struct Builder<const C:bool>(Box<[u64;2]>);
struct State<const C:bool>{h:u64,factor:u64}
impl<const C:bool> BuildHasher for Builder<C> {
    type Hasher=State<C>;
    fn build_hasher(&self)->Self::Hasher {State{h:self.0[0],factor:self.0[1]}}
}
impl<const C:bool> Hasher for State<C> {
    fn write(&mut self,bytes:&[u8]) {for &b in bytes {self.h=(self.h^u64::from(b)).rotate_left(9).wrapping_mul(self.factor);}}
    fn finish(&self)->u64 {if C {31}else{self.h}}
}
fn fold(h:u64,x:u64)->u64 {h.wrapping_mul(33).wrapping_add(x)}
fn case<const C:bool>(seed:u64,mode:u64,accept:bool)->u64 {
    let residents = if mode == 2 { 16 } else { 6 };
    let b=Builder::<C>(Box::new([seed,0x100000001b3]));let salt=b.0.as_ptr();
    let mut map=HashMap::with_hasher(b);let mut original=Vec::new();
    for i in 0..residents {
        let k=Key::new(i);let value=Box::new([100+i,(100+i)^90]);
        original.push((k.0.as_ptr(),value.as_ptr()));assert!(map.insert(k,value).is_none());
    }
    let k=if mode==1 {3}else{residents};let key=Key::new(k);let v=700+k;
    let value=Box::new([v,v^90]);let kp=key.0.as_ptr();let vp=value.as_ptr();
    let mut h=7;
    if accept {
        match map.entry(key) {Entry::Vacant(slot)=>{slot.insert(value);},Entry::Occupied(_)=>panic!("duplicate accepted")};
        original.push((kp,vp));
    } else {
        if mode!=1 {assert!(map.try_reserve(usize::MAX).is_err());}
        assert_eq!(map.contains_key(&key),mode==1);
        h=fold(fold(fold(h,key.0[0]),value[0]),u64::from(mode==1));
    }
    for (i,(kp,vp)) in original.into_iter().enumerate() {
        let q=Key::new(i as u64);assert_ne!(q.0.as_ptr(),kp);
        let (key,value)=map.get_key_value(&q).unwrap();drop(q);
        assert_eq!((key.0.as_ptr(),value.as_ptr()),(kp,vp));
        h=fold(fold(h,key.0[0]),value[0]);
    }
    assert_eq!(map.hasher().0.as_ptr(),salt);fold(h,u64::from(accept))
}
fn set_case<const C:bool>(seed:u64,mode:u64,accept:bool)->u64 {
    let residents = if mode == 2 { 16 } else { 6 };
    let b=Builder::<C>(Box::new([seed,0x100000001b3]));let salt=b.0.as_ptr();
    let mut set=HashSet::with_hasher(b);let mut ids=Vec::new();
    for i in 0..residents {let k=Key::new(i);ids.push(k.0.as_ptr());assert!(set.insert(k));}
    let k=if mode==1 {3}else{residents};let key=Key::new(k);let ptr=key.0.as_ptr();let mut h=7;
    if accept {assert!(set.insert(key));ids.push(ptr);}
    else if mode==1 {assert!(!set.insert(key));}
    else {assert!(set.try_reserve(usize::MAX).is_err());h=key.0[0];}
    for (i,id) in ids.iter().enumerate() {
        let q=Key::new(i as u64);assert_ne!(q.0.as_ptr(),*id);
        let stored=set.get(&q).unwrap();drop(q);assert_eq!(stored.0.as_ptr(),*id);h=fold(h,stored.0[0]);
    }
    let q=Key::new(3);let k=set.take(&q).unwrap();drop(q);assert_eq!(k.0.as_ptr(),ids[3]);h=fold(h,k.0[0]);
    assert_eq!(set.hasher().0.as_ptr(),salt);fold(h,u64::from(accept))
}
fn main() {
    for l in io::stdin().lock().lines() {
        let xs=l.unwrap().split_whitespace().map(|s|s.parse::<u64>().unwrap()).collect::<Vec<_>>();
        let [algorithm,seed,mode,accept]=xs[..] else{panic!("bad row")};
        let h=match algorithm {
            0=>case::<false>(seed,mode,accept==1),1|2=>case::<true>(seed,mode,accept==1),
            3=>set_case::<false>(seed,mode,accept==1),4|5=>set_case::<true>(seed,mode,accept==1),_=>unreachable!(),
        };println!("{}",h);
    }
}
