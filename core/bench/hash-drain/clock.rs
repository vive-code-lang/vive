use std::collections::{HashMap, HashSet};
use std::hash::Hash;

trait Item: Sized {
    fn key(i:u64) -> Self;
    fn value(i:u64) -> Self;
    fn tag(&self) -> u64;
    fn matches_value(&self,i:u64) -> bool;
}
impl Item for u64 {
    fn key(i:u64)->Self { i }
    fn value(i:u64)->Self { i^90 }
    fn tag(&self)->u64 { *self }
    fn matches_value(&self,i:u64)->bool { *self==i^90 }
}
impl Item for Box<[u64]> {
    fn key(i:u64)->Self { Box::from([i,i^90]) }
    fn value(i:u64)->Self { Self::key(i) }
    fn tag(&self)->u64 { self[0] }
    fn matches_value(&self,i:u64)->bool { self[0]==i && self[1]==i^90 }
}

struct Case { n:u64, first:u64, limit:usize, holes:bool, refill:u64, mode:u64 }
impl Case {
    fn new(n:u64,mode:u64)->Self {
        Self { n,mode,first:if mode==6 {0} else {n},holes:mode==5,refill:if mode==5 {n/2} else {0},
               limit:match mode { 2|5=>n, 3=>16, 4=>n/2, _=>0 } as usize }
    }
    fn consume<T>(&self,old:usize,mut d:impl ExactSizeIterator<Item=T>,
                  decode:impl Fn(T)->(u64,bool))->(u64,u64,bool) {
        let (mut read,mut sum,mut valid)=(0,0u64,true);
        for item in d.by_ref().take(self.limit) {
            let (tag,ok)=decode(item);
            valid &= ok && tag<self.n && (!self.holes || tag%2==1);
            read+=1;sum=sum.wrapping_add(tag);
        }
        valid &= d.len()==old-read;
        (read as u64,sum,valid)
    }
    fn digest(&self,old:usize,observed:(u64,u64,bool),len:usize,cap:usize)->u64 {
        let (read,sum,valid)=observed;
        let sum=if self.mode==2 || self.holes {sum} else {0};
        [old as u64,read,u64::from(valid && cap>=self.n as usize),sum,len as u64]
            .into_iter().fold(7u64,|h,x|h.wrapping_mul(33).wrapping_add(x))
    }
}

fn map<V:Item>(c:Case)->u64 {
    let mut table=HashMap::with_capacity(c.n as usize);
    for i in 0..c.first { table.insert(i,V::value(i)); }
    if c.holes { for i in (0..c.first).step_by(2) { table.remove(&i); } }
    let old=table.len();
    let obs=if c.mode!=0 { c.consume(old,table.drain(),|(k,v)|(k,v.matches_value(k))) } else { (0,0,true) };
    for i in 0..c.refill { table.insert(i,V::value(i)); }
    c.digest(old,obs,table.len(),table.capacity())
}
fn set<K:Item+Hash+Eq>(c:Case)->u64 {
    let mut table=HashSet::with_capacity(c.n as usize);
    for i in 0..c.first { table.insert(K::key(i)); }
    if c.holes { for i in (0..c.first).step_by(2) { let query=K::key(i); table.take(&query); } }
    let old=table.len();
    let obs=if c.mode!=0 { c.consume(old,table.drain(),|k|(k.tag(),true)) } else { (0,0,true) };
    for i in 0..c.refill { table.insert(K::key(i)); }
    c.digest(old,obs,table.len(),table.capacity())
}

macro_rules! export {
    ($name:ident,$table:ident,$item:ty) => {
        #[no_mangle]
        pub extern "C" fn $name(n:u64,mode:u64,out:&mut u64)->bool {
            *out=$table::<$item>(Case::new(n,mode));true
        }
    };
}
export!(run_map_word,map,u64);
export!(run_map_owner,map,Box<[u64]>);
export!(run_set_word,set,u64);
export!(run_set_owner,set,Box<[u64]>);
