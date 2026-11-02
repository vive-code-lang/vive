mod view;
#[no_mangle]
pub unsafe extern "C" fn rust_opt_fold(p:*mut u8,n:usize,stop:u64,seed:u64,out:*mut u64)->bool {
    if !view::admitted(p as usize,n,out) {return false}
    let(mut state,mut byte,mut key)=(seed,0,0);
    for i in 0..stop as usize {if i>=n {if n!=0 {*p=state as u8}return false}
        byte=*p.add(i) as u64;key=(state^byte)&255;key^=key<<13;state=(state>>8)^key;}
    *out=state^byte^key;true
}
