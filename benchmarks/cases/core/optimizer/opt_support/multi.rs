pub fn admitted(views:&[(usize,usize)],results:&[*mut u64])->bool {
    use crate::view::{valid,disjoint};
    if views.iter().any(|&(p,n)|!valid(p,n)) {return false}
    results.iter().enumerate().all(|(i,&p)|{
        valid(p as usize,8)
            && views.iter().all(|&(v,n)|disjoint(v,n,p as usize,8))
            && results[..i].iter().all(|&q|disjoint(p as usize,8,q as usize,8))
    })
}
