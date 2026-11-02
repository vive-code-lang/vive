mod range{include!("ranges.rs");}use range::*;
fn fits(n:usize,o:u64,p:u64,rev:bool,h:u64,w:u64)->bool{
    if o>n as u64{return false;}if h==0{return true;}let room=n as u64-o;
    w<=room && (h==1 || p<=if rev{o}else{room-w}/(h-1))
}
unsafe fn work<const U:usize>(mut s:*const u8,mut d:*mut u8,stride:isize,w:usize,h:usize,x:i32,y:i32,avg:bool){
    let get=|p:*const u8|if U==1{*p as i32}else{u16::from_le_bytes([*p,*p.add(1)]) as i32};
    for row in 0..h {if x==0 && y==0 && !avg{std::ptr::copy_nonoverlapping(s,d,w*U);}
        else{for i in 0..w{let p=s.add(i*U);let q=if y!=0{p.offset(stride)}else{p};
            let col=if x==0{0}else{U};let a=get(p);let b=get(p.add(col));let c=get(q);let e=get(q.add(col));
            let v=((8-x)*(8-y)*a+x*(8-y)*b+(8-x)*y*c+x*y*e+32)>>6;
            let out=d.add(i*U);let v=if avg{(v+get(out)+1)>>1}else{v};*out=v as u8;if U==2{*out.add(1)=(v>>8) as u8;}}}
        if row+1<h{s=s.offset(stride);d=d.offset(stride);}
    }
}
#[no_mangle]pub unsafe extern "C" fn rust_video_chroma(s:*const u8,n:usize,d:*mut u8,cap:usize,so:u64,off:u64,stride:u64,depth:u64,w:u64,h:u64,x:u64,y:u64,avg:u64,out:*mut u64)->bool{
    if !admitted([read(s,n),write(d,cap),result(out)]) || !matches!(depth,8|9|10|12|14)||!matches!(w,2|4|8)||x>7||y>7||avg>1{return false;}
    let u=if depth==8{1}else{2};let pitch=(stride as i64).unsigned_abs();let reverse=stride>>63!=0;
    if h>0 && (pitch%u!=0||pitch<w*u || (h==u64::MAX&&y!=0)){return false;}
    if !fits(n,so,pitch,reverse,h+u64::from(h!=0&&y!=0),(w+u64::from(x!=0))*u) || !fits(cap,off,pitch,reverse,h,w*u){return false;}
    if h>0{let p=s.add(so as usize);let q=d.add(off as usize);if u==1{work::<1>(p,q,stride as isize,w as usize,h as usize,x as i32,y as i32,avg!=0);}
        else{work::<2>(p,q,stride as isize,w as usize,h as usize,x as i32,y as i32,avg!=0);}}
    out.write(w*h);true
}
