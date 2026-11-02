mod range{include!("ranges.rs");}use range::*;
unsafe fn block<const U:usize>(s:*const u8,d:*mut u8,w:usize,h:usize,a:usize,b:usize,sp:usize,dp:usize,sn:bool,dn:bool,dir:u64){
    for base in (0..h).step_by(8){for x in a..b{let col=if dir&2!=0{w-1-x}else{x};let outrow=if dn{b-1-x}else{x-a};
        for y in base..h.min(base+8){let row=if (dir&1!=0)!=sn{h-1-y}else{y};
            std::ptr::copy_nonoverlapping(s.add(row*sp+col*U),d.add(outrow*dp+y*U),U);}}}
}
#[no_mangle]pub unsafe extern "C" fn rust_video_transpose(s:*const u8,n:usize,d:*mut u8,cap:usize,w:u64,h:u64,a:u64,b:u64,u:u64,sp:u64,dp:u64,sn:u64,dn:u64,dir:u64,out:*mut u64)->bool{
    if !admitted([read(s,n),write(d,cap),result(out)])||w==0||h==0||w>i32::MAX as u64||h>i32::MAX as u64||a>b||b>w||sn>1||dn>1||dir>3||sp>0x80000000||dp>0x80000000||
        !matches!(u,1|2|3|4|6|8|12|16)||w*u>sp||h*u>dp||(n as u64)<(h-1)*sp+w*u{return false;}
    if a!=b{if (cap as u64)<(b-a-1)*dp+h*u{return false;}
        match u{1=>block::<1>(s,d,w as usize,h as usize,a as usize,b as usize,sp as usize,dp as usize,sn!=0,dn!=0,dir),2=>block::<2>(s,d,w as usize,h as usize,a as usize,b as usize,sp as usize,dp as usize,sn!=0,dn!=0,dir),3=>block::<3>(s,d,w as usize,h as usize,a as usize,b as usize,sp as usize,dp as usize,sn!=0,dn!=0,dir),4=>block::<4>(s,d,w as usize,h as usize,a as usize,b as usize,sp as usize,dp as usize,sn!=0,dn!=0,dir),6=>block::<6>(s,d,w as usize,h as usize,a as usize,b as usize,sp as usize,dp as usize,sn!=0,dn!=0,dir),8=>block::<8>(s,d,w as usize,h as usize,a as usize,b as usize,sp as usize,dp as usize,sn!=0,dn!=0,dir),12=>block::<12>(s,d,w as usize,h as usize,a as usize,b as usize,sp as usize,dp as usize,sn!=0,dn!=0,dir),16=>block::<16>(s,d,w as usize,h as usize,a as usize,b as usize,sp as usize,dp as usize,sn!=0,dn!=0,dir),_=>unreachable!()}}
    out.write((b-a)*h*u);true
}
