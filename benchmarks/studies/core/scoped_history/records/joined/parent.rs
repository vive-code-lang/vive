unsafe extern "C" {
    fn hand_join(b:*const u8,bn:usize,c:*const u8,cn:usize,x:*mut u64,y:*mut u64)->u64;
}
fn fits(data:&[u8],pos:u64,lim:u64)->bool {
    pos>=lim || 1+(lim-1-pos)/6<=(data.len() as u64).saturating_sub(pos)/6
}
fn walk(data:&[u8],pos:u64,lim:u64,init:u64)->(u64,u64,u64){
    if pos>=lim{return (0,pos,init)}
    let tail=data.get(pos as usize..).unwrap_or(&[]);
    let required=1+(lim-1-pos)/6;let fitted=tail.len() as u64/6;
    let span=(required.min(fitted)*6) as usize;
    let last=||if span==0 {init} else {u32::from_le_bytes(tail[span-4..span].try_into().unwrap()) as u64};
    if required<=fitted{return (0,pos+span as u64,last())}
    if let Some(b)=tail[span..].first_chunk::<2>(){return (8,pos+span as u64+2,u16::from_be_bytes(*b) as u64)}
    (4,pos+span as u64,last())
}
unsafe fn borrow<'a>(p:*const u8,n:usize)->&'a[u8]{
    if n==0 {&[]} else {unsafe{std::slice::from_raw_parts(p,n)}}
}
unsafe fn parent<const K:u8>(a:*const u8,an:usize,b:*const u8,bn:usize,c:*const u8,cn:usize,
    start:u64,lim:u64,seed:u64,mode:u64,code:*mut u64,pos:*mut u64,value:*mut u64,lhs:*mut u64,rhs:*mut u64)->bool{
    if an>isize::MAX as usize || bn>isize::MAX as usize {return false}
    let data=unsafe{borrow(a,an)};let left=unsafe{borrow(b,bn)};
    let(mut x,mut y)=(seed,seed^123);
    let (status,p,v,x,y)=if K==3 && mode==0 {
        (u64::from(fits(data,start,lim)),start,seed,seed,seed)
    }else{
        let mut row=(0,start,seed);
        if K==0 || K==2 {row=walk(data,start,lim,seed);if K==2 {x^=row.2;}}
        let s=if mode!=0 {unsafe{hand_join(b,bn,c,cn,&mut x,&mut y)}} else {16};
        if K==1 {row=walk(data,start,lim,x)}
        if K==2 {row=walk(left,start,lim,y)}
        (s*16+row.0,row.1,row.2,x,y)
    };
    unsafe{*code=status;*pos=p;*value=v;*lhs=x;*rhs=y;}true
}
macro_rules! root { ($name:ident,$k:expr)=>{
    #[unsafe(no_mangle)] pub unsafe extern "C" fn $name(a:*const u8,an:usize,b:*const u8,bn:usize,c:*const u8,cn:usize,
        start:u64,lim:u64,seed:u64,mode:u64,o:*mut u64,p:*mut u64,v:*mut u64,x:*mut u64,y:*mut u64)->bool{
        unsafe{parent::<$k>(a,an,b,bn,c,cn,start,lim,seed,mode,o,p,v,x,y)}
    }
};}
root!(hand_before_join,0);root!(hand_after_join,1);root!(hand_two_loops,2);root!(hand_branch_join,3);
