// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn rust_audio_aes3(src:*const u8,bytes:usize,dst:*mut u8,cap:usize,mode:u64,phase:u64,out:&mut u64,next:&mut u64,kind:&mut u64)->bool{
    let (channels,bits,lane)=match mode{0=>(2,16,2),1|2=>(6,24,4),_=>return false};
    let pack=mode!=2;let stride=bits/4+1;let native=channels*lane;let wire=channels/2*stride;
    let group=if pack{native}else{wire};let frames=bytes/group;let payload=frames*wire;
    let size=if pack{4+payload}else{frames*native};
    if bytes%group!=0||size>cap||pack&&(phase>=192||payload>65535){return false;}
    let data=unsafe{slice::from_raw_parts(src,bytes)};let dst=unsafe{slice::from_raw_parts_mut(dst,size)};
    if pack{
        let header=((payload as u32)<<16)|(((channels/2-1) as u32)<<14)|(((bits-16) as u32)<<2);
        dst[..4].copy_from_slice(&header.to_be_bytes());
        for (i,(pair,wire)) in data.chunks_exact(lane*2).zip(dst[4..].chunks_exact_mut(stride)).enumerate(){
            let load=|p:&[u8]|{let value=p.iter().rev().fold(0u64,|v,b|(v<<8)|u64::from(*b));value>>(8*lane-bits)};
            let frame=i/(channels/2);
            let marker=u64::from((phase+frame as u64)%192==0)<<(bits+3);
            let mut value=load(&pair[..lane])|(load(&pair[lane..])<<(bits+4))|marker;
            for b in wire{*b=(value as u8).reverse_bits();value>>=8;}
        }
        *next=(phase+frames as u64)%192;*kind=0;
    }else{
        for (pair,lanes) in data.chunks_exact(stride).zip(dst.chunks_exact_mut(8)){
            let mut value=pair.iter().rev().fold(0u64,|v,b|(v<<8)|u64::from(b.reverse_bits()));
            for out in lanes.chunks_exact_mut(4){out.copy_from_slice(&((value as u32)<<(32-bits)).to_le_bytes());value>>=bits+4;}
        }
        *next=0;*kind=32;
    }
    *out=size as u64;true
}
