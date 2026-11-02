// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
fn narrow(mode:u8,sub:usize,index:i32,previous:i32)->(i32,i32,i32){
    let absolute=sub==0||sub==2&&mode>=2;
    let sixths=match (absolute,mode){
        (true,7) if index<463=>index+105,(true,7)=>(index-368)*6,
        (true,_) if index<197=>(index+58)*2,(true,_)=>(index-112)*6,
        (false,7)=>(previous-5).clamp(18,134)*6+index-3,
        (false,0..=3)=>(previous-5).clamp(20,134)*6+match index{0..=3=>index*6,4..=11=>index*2+12,_=>(index-6)*6},
        (false,5)=>(previous-10).clamp(20,124)*6+index*2-4,
        (false,_)=>(previous-5).clamp(20,134)*6+index*2-4,
    };
    let lag=(sixths+2)/6;(lag,(sixths+2)%6,lag)
}
fn broad(mode:u8,sub:usize,index:i32,previous:i32)->(i32,i32,i32){
    let absolute=sub==0||sub==2&&mode!=0;
    let (quarter,round)=if !absolute{
        if mode<2{(4*previous+2*index,2)}else{(4*previous+index,1)}
    }else if mode<2{
        if index<116{(2*index+136,2)}else{(4*(index-24),0)}
    }else if index<376{(index+136,1)}else if index<440{(2*(index-120),2)}else{(4*(index-280),0)};
    let lag=(quarter+round)/4;
    (lag,quarter+2-4*lag,if absolute{(quarter/4-8).clamp(34,216)}else{previous})
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_amr_pitch(src:*const u8,n:usize,dst:*mut u8,cap:usize,wide:u64,final_state:&mut u64)->bool{
    if wide>1||n%9!=0||cap<n/9*8{return false;}
    let input=unsafe{slice::from_raw_parts(src,n)};let output=unsafe{slice::from_raw_parts_mut(dst,n/9*8)};
    let mut state=0;
    for (frame,out) in input.chunks_exact(9).zip(output.chunks_exact_mut(8)){
        if u64::from(frame[0])>7+wide{return false;}
        for (sub,pair) in frame[1..].chunks_exact(2).enumerate(){
            let index=i32::from(u16::from_le_bytes([pair[0],pair[1]]));
            let (lag,phase,next)=if wide==0{narrow(frame[0],sub,index,state)}else{broad(frame[0],sub,index,state)};
            out[2*sub]=lag as u8;out[2*sub+1]=phase as u8;state=next;
        }
    }
    *final_state=state as u64;true
}
