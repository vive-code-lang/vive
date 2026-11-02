// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
fn get(p:&[u8],at:usize)->u32 {u32::from_le_bytes(p[at..at+4].try_into().unwrap())}
fn put(p:&mut[u8],at:usize,v:u32){p[at..at+4].copy_from_slice(&v.to_le_bytes());}
fn advance(p:&mut[u8],side:usize,pred:u32,input:u32,narrow:bool,clip:bool)->u32 {
    let at=8+4*side;let weight=get(p,at) as i32;
    let product=i64::from(weight)*i64::from(pred as i32)+512;
    let scaled=if narrow {i64::from(product as i32>>10)} else {product>>10};
    if input!=0 && pred!=0 {
        let delta=get(p,0) as i32;
        let updated=if ((input^pred) as i32)<0 {weight.wrapping_sub(delta)} else {weight.wrapping_add(delta)};
        put(p,at,if clip {updated.clamp(-1024,1024)} else {updated} as u32);
    }
    input.wrapping_add(scaled as u32)
}
fn ordinary(p:&mut[u8],side:usize,term:i32,pos:usize,input:u32,narrow:bool)->u32 {
    let start=16+32*side;
    let (pred,slot)=if term>8 {
        let a=get(p,start);let b=get(p,start+4);put(p,start+4,a);
        (if term&1!=0 {a.wrapping_mul(2).wrapping_sub(b)} else {(a.wrapping_mul(3).wrapping_sub(b) as i32>>1) as u32},0)
    } else {(get(p,start+pos*4),(pos.wrapping_add(term as usize))&7)};
    let result=advance(p,side,pred,input,narrow,false);put(p,start+slot*4,result);result
}
fn pass(p:&mut[u8],pos:usize,stereo:bool,narrow:bool,l:&mut u32,r:&mut u32) {
    let term=get(p,4) as i32;
    if !stereo || term>0 {
        *l=ordinary(p,0,term,pos,*l,narrow);
        if stereo {*r=ordinary(p,1,term,pos,*r,narrow);}
    } else if term == -1 {
        *l=advance(p,0,get(p,16),*l,narrow,true);*r=advance(p,1,*l,*r,narrow,true);put(p,16,*r);
    } else {
        *r=advance(p,1,get(p,48),*r,narrow,true);
        let prev=if term == -3 {let a=get(p,16);put(p,16,*r);a} else {*r};
        *l=advance(p,0,prev,*l,narrow,true);put(p,48,*l);
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_wv_predict(state:*mut u8,n:usize,input:*const u8,len:usize,
    out:*mut u8,cap:usize,terms:u64,stereo:u64,narrow:u64,joint:u64,final_crc:&mut u64)->bool {
    if stereo>1||terms>16||80*terms>n as u64||len>cap||len%(4*(1+stereo as usize))!=0{return false;}
    let state=unsafe{slice::from_raw_parts_mut(state,80*terms as usize)};
    let input=unsafe{slice::from_raw_parts(input,len)};
    let out=unsafe{slice::from_raw_parts_mut(out,len)};
    let stride=4*(1+stereo as usize);let mut crc=u32::MAX;
    for (i,(src,dst)) in input.chunks_exact(stride).zip(out.chunks_exact_mut(stride)).enumerate(){
        let mut l=get(src,0);let mut r=if stereo!=0{get(src,4)}else{0};
        for p in state.chunks_exact_mut(80){pass(p,i&7,stereo!=0,narrow!=0,&mut l,&mut r);}
        if stereo!=0&&narrow!=0&&i64::from(l as i32).abs()+i64::from(r as i32).abs()>524288{return false;}
        if stereo==0&&terms==0 {l=0;}
        if stereo!=0&&joint!=0{r=r.wrapping_sub((l as i32>>1) as u32);l=l.wrapping_add(r);}
        put(dst,0,l);crc=crc.wrapping_mul(3).wrapping_add(l);
        if stereo!=0{put(dst,4,r);crc=crc.wrapping_mul(3).wrapping_add(r);}
    }
    *final_crc=u64::from(crc);true
}
