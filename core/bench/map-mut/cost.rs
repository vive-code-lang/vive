use std::{collections::{HashMap,hash_map::DefaultHasher},hash::BuildHasherDefault,slice};

#[cfg(not(owned_items))]
type Item=u64;
#[cfg(owned_items)]
type Item=Box<[u64]>;
type Map=HashMap<Item,Item,BuildHasherDefault<DefaultHasher>>;

trait Payload {
    fn make(v:u64)->Self;
    fn tag(&self)->u64;
    fn assign(&mut self,v:u64);
}
impl Payload for u64 {
    fn make(v:u64)->Self{v}
    fn tag(&self)->u64{*self}
    fn assign(&mut self,v:u64){*self=v}
}
impl Payload for Box<[u64]> {
    fn make(v:u64)->Self{vec![v,v^90].into_boxed_slice()}
    fn tag(&self)->u64{self[0]}
    fn assign(&mut self,v:u64){self[0]=v;self[1]=v^90;}
}

#[inline(always)]
fn write(out:&mut [u8],i:usize,v:u64)->Option<()> {
    out.get_mut(i*8..i*8+8)?.copy_from_slice(&v.to_le_bytes());
    Some(())
}

#[inline(always)]
fn update(v:&mut Item,id:u64,change:u64) {
    if change==1 {v.assign(id^512);}
    if change==2 {*v=Item::make(id^512);}
}

#[no_mangle]
#[inline(never)]
pub fn edit_keys(map:&mut Map,out:&mut [u8],n:usize,salt:u64,limit:usize,change:u64)->Option<usize>{
    let mut seen=0;
    let mut it=map.iter_mut();
    while it.len()==n-seen {
        if seen==limit {return Some(seen);}
        let Some((key,v))=it.next() else {return Some(seen)};
        let id=v.tag()^256;
        if key.tag()!=((id<<6)|salt) {return None;}
        write(out,seen,id)?;
        update(v,id,change);
        seen+=1;
    }
    None
}

#[no_mangle]
#[inline(never)]
pub fn edit_values(map:&mut Map,out:&mut [u8],n:usize,limit:usize,change:u64)->Option<usize>{
    let mut seen=0;
    let mut it=map.values_mut();
    while it.len()==n-seen {
        if seen==limit {return Some(seen);}
        let Some(v)=it.next() else {return Some(seen)};
        let id=v.tag()^256;
        write(out,seen,id)?;
        update(v,id,change);
        seen+=1;
    }
    None
}

#[no_mangle]
pub unsafe extern "C" fn vive_edited(dst:*mut u8,bytes:usize,cap:usize,n:usize,salt:u64,limit:usize,mode:u64,change:u64,result:*mut u64)->bool{
    let out=if bytes==0 {&mut []} else {slice::from_raw_parts_mut(dst,bytes)};
    let mut map=Map::with_capacity_and_hasher(cap,Default::default());
    for i in 0..n as u64 {map.insert(Item::make((i<<6)|salt),Item::make(i^256));}
    let seen=if mode==0 {edit_keys(&mut map,out,n,salt,limit,change)} else {edit_values(&mut map,out,n,limit,change)};
    let Some(seen)=seen else {return false};
    for (k,v) in map {
        let key=k.tag();let id=(key>>6) as usize;
        if key&63!=salt || id>=n || write(out,n+id,v.tag()).is_none(){return false;}
    }
    result.write(seen as u64);true
}
