mod view;mod multi;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_strip(a:*const u8,n:usize,b:*const u8,m:usize,first:u64,cap:u64,seed:u64,
    status:*mut u64,result:*mut u64,next:*mut u64,last:*mut u64)->bool {
    if !multi::admitted(&[(a as usize,n),(b as usize,m)],&[status,result,next,last]) {return false}
    let(mut i,mut x,mut sum)=(first,0u64,seed);
    while i<=cap {
        if i>n as u64 || (n as u64)-i<2 {break}
        x=u16::from_le_bytes([*a.add(i as usize),*a.add(i as usize+1)]) as u64;
        if i>m as u64 || (m as u64)-i<2 {break}
        let y=u16::from_be_bytes([*b.add(i as usize),*b.add(i as usize+1)]) as u64;
        sum=sum.wrapping_add(x*y);i+=2;
    }
    *status=(i>cap) as u64;*next=i;*last=x;*result=(sum as i32 as i64) as u64;true
}
