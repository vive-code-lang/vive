extern "C" {
    fn slice_clock_elapsed(reset: u64, result: &mut u64) -> bool;
    fn rotation_meter(active: u64) -> bool;
}
struct Resident { rank: u64, id: u64, _payload: Box<[u64]> }
struct Projected { rank: u64, position: usize, ticket: Option<Box<[u64]>> }

fn rank_of(i: u64, n: u64, shape: u64) -> u64 {
    match shape { 0=>i, 1=>n-i, 2=>(i*11939+17)%23, 3=>1, _=>i.min(n-i) }
}
fn cached(child: &mut [Resident], reverse: bool, forbidden: u64) -> bool {
    if child.len()<2 { return true; }
    let mut keys=Vec::with_capacity(child.len());
    for (position,item) in child.iter().enumerate() {
        if item.id == forbidden { return false; }
        let tag=item.id+4096;
        keys.push(Projected { rank: if reverse { !item.rank } else { item.rank },
                              position, ticket: Some(Box::from([tag,tag^90])) });
    }
    keys.sort_unstable_by_key(|k|(k.rank,k.position));
    if cfg!(settled) {
        let mut ok=true;
        for key in &mut keys { ok &= key.ticket.take().unwrap()[0] != forbidden; }
        if !ok { return false; }
    }
    for i in 0..child.len() {
        let mut at=i;
        while keys[at].position != i {
            let next=keys[at].position;
            child.swap(at,next);
            keys[at].position=at;
            at=next;
        }
        keys[at].position=at;
    }
    true
}

#[no_mangle]
pub extern "C" fn vive_projected_sort(n:u64, cut:u64, which:u64, shape:u64, reverse:u64,
                                      forbidden:u64, out:&mut u64)->bool {
    if n==u64::MAX { return unsafe { slice_clock_elapsed(cut,out) }; }
    let mut cells:Vec<_>=(0..n).map(|i| {
        let id=i+1;
        Resident { rank:rank_of(i,n,shape), id, _payload:Box::from([id,id^90]) }
    }).collect();
    unsafe {rotation_meter(1);}
    let ok=if let Some((left,right))=cells.split_at_mut_checked(cut as usize) {
        let child=if which==0 {left} else {right};
        if cfg!(stable) {
            child.sort_by(|a,b| if reverse==0 {a.rank.cmp(&b.rank)} else {b.rank.cmp(&a.rank)});
            true
        } else { cached(child,reverse!=0,forbidden) }
    } else {false};
    unsafe {rotation_meter(0);}
    *out=cells.into_iter().rev().fold(7+u64::from(ok),|h,x|h.wrapping_mul(33).wrapping_add(x.id));
    true
}
