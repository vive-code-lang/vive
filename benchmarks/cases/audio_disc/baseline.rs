// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn rust_audio_disc(src:*const u8,n:usize,dst:*mut u8,cap:usize,bd:u64,encode:u64,
    bits:u64,channels:u64,written:&mut u64)->bool{
    if bd>1||encode>1||!matches!(bits,16|24)||!matches!(channels,2|6){return false;}
    let (wire,native)=if bits==16{(2,2)}else{(3,4)};
    let lanes=if bd!=0{channels as usize}else if bits==24{4}else{1};
    let (from,to)=if encode!=0{(native*lanes,wire*lanes)}else{(wire*lanes,native*lanes)};
    let size=n/from*to;if n%from!=0||cap<size{return false;}
    let input=unsafe{slice::from_raw_parts(src,n)};let out=unsafe{slice::from_raw_parts_mut(dst,size)};
    const SURROUND:[usize;6]=[0,1,2,4,5,3];
    for (a,b) in input.chunks_exact(from).zip(out.chunks_exact_mut(to)){
        for slot in 0..lanes{
            let lane=if bd!=0&&channels==6{SURROUND[slot]}else{slot};
            let high=slot*if bd!=0{wire}else{2};
            let low=if bd!=0{high+2}else{lanes*2+slot};
            let i=lane*native;
            if encode==1{
                b[high]=a[i+native-1];b[high+1]=a[i+native-2];
                if wire==3{b[low]=a[i+1];}
            }else{
                b[i+native-1]=a[high];b[i+native-2]=a[high+1];
                if wire==3{b[i]=0;b[i+1]=a[low];}
            }
        }
    }
    *written=size as u64;true
}
