mod range{include!("ranges.rs");}use range::*;
#[no_mangle]pub unsafe extern "C" fn rust_video_cyuv(p:*const u8,n:usize,y:*mut u8,yn:usize,u:*mut u8,un:usize,v:*mut u8,vn:usize,w:u64,h:u64,row:u64,mode:u64,aura:u64)->bool{
    if !admitted([read(p,n),write(y,yn),write(u,un),write(v,vn)])||w==0||w%4!=0||w>i32::MAX as u64||h>i32::MAX as u64||row>=h{return false;}
    if mode==1{let size=2*w;let off=(h-1-row)*size;if yn as u64!=size||off+size>n as u64{return false;}
        std::ptr::copy_nonoverlapping(p.add(off as usize),y,yn);return true;}
    let groups=w as usize/4;let start=48+row as usize*groups*3;
    if mode!=0||aura>1||yn!=w as usize||un!=groups||vn!=groups||start+3*groups>n{return false;}
    let src=std::slice::from_raw_parts(p,n);let ys=std::slice::from_raw_parts_mut(y,yn);
    let us=std::slice::from_raw_parts_mut(u,un);let vs=std::slice::from_raw_parts_mut(v,vn);
    let (yt,ut,vt)=(&src[16*aura as usize..],&src[16+16*aura as usize..],&src[32..]);
    let (mut yy,mut uu,mut vv)=(0u8,0u8,0u8);
    for (i,triple) in src[start..start+3*groups].chunks_exact(3).enumerate(){let(a,b,c)=(triple[0],triple[1],triple[2]);
        if i==0{yy=a<<4;uu=a&240;vv=b&240;}else{yy=yy.wrapping_add(yt[(a&15)as usize]);uu=uu.wrapping_add(ut[(a>>4)as usize]);vv=vv.wrapping_add(vt[(b>>4)as usize]);}
        us[i]=uu;vs[i]=vv;ys[4*i]=yy;
        for (j,index) in [b&15,c&15,c>>4].into_iter().enumerate(){yy=yy.wrapping_add(yt[index as usize]);ys[4*i+j+1]=yy;}
    }true
}
