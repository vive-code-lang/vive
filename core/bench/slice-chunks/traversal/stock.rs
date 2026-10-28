#[cfg(owner)]
type Element=Box<[u64]>;
#[cfg(not(owner))]
type Element=u64;

#[cfg(owner)]
fn make(v:u64)->Element { Box::from([v,v^90]) }
#[cfg(not(owner))]
fn make(v:u64)->Element { v }

pub struct Fixture(Vec<Element>);

#[no_mangle]
pub extern "C" fn state_make(n:u64,_mode:u64)->*mut Fixture {
    let data=(0..n).map(|i|make(i.wrapping_mul(33).wrapping_add(7))).collect();
    Box::into_raw(Box::new(Fixture(data)))
}

#[inline]
fn read(h:u64,v:&[Element])->u64 {
    let h=h.wrapping_mul(33).wrapping_add(v.len() as u64);
    if v.is_empty() { h } else {
        h.wrapping_mul(33).wrapping_add((v.first()==v.last()) as u64)
    }
}

#[inline]
fn walk<'a,I>(mut it:I,alternate:bool)->u64 where I:DoubleEndedIterator<Item=&'a [Element]> {
    let mut h=7u64;
    let mut back=false;
    loop {
        let v=if back {it.next_back()} else {it.next()};
        let Some(v)=v else {return h};
        h=read(h,v);
        back^=alternate;
    }
}

#[no_mangle]
pub extern "C" fn state_query(s:&Fixture,mode:u64,result:&mut u64)->bool {
    let d=&s.0;
    *result=match mode {
        0=>read(7,d),
        1=>walk(d.windows(1),false),
        2=>walk(d.windows(3),false),
        3=>walk(d.windows(8),true),
        4=>walk(d.chunks(1),false),
        5=>walk(d.chunks(3),false),
        6=>walk(d.chunks(8),true),
        7=>walk(d.rchunks(3),true),
        8=>{let it=d.chunks_exact(3);let rest=it.remainder();read(walk(it,false),rest)}
        9=>{let it=d.rchunks_exact(8);let rest=it.remainder();read(walk(it,true),rest)}
        10=>{let it=d.chunks_exact(usize::MAX);let rest=it.remainder();read(walk(it,false),rest)}
        11=>walk(d.windows(usize::MAX),false),
        _=>unreachable!(),
    };
    true
}

#[no_mangle]
pub unsafe extern "C" fn state_drop(f:*mut Fixture) {
    // The common benchmark driver returns exactly state_make's pointer once.
    drop(unsafe {Box::from_raw(f)});
}
