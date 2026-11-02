// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
#[no_mangle]
pub unsafe extern "C" fn rust_audio_mp3_window(history:*const f32,nh:usize,dct:*const f32,nd:usize,
    window:*const f32,nw:usize,output:*mut f32,cap:usize,path:u64,dither:u64,produced:&mut u64)->bool{
    if nh<2048||nd<128||nw<3072||cap<128||path>2||path==0&&dither>u32::MAX as u64{return false;}
    let h=unsafe{slice::from_raw_parts(history,512)};let dct=unsafe{slice::from_raw_parts(dct,32)};
    let w=unsafe{slice::from_raw_parts(window,768)};let out=unsafe{slice::from_raw_parts_mut(output,32)};
    let sample=|i:usize|if i<32{dct[i]}else{h[i]};
    let dot=|p:usize,c:usize,step:usize,negative:bool,start:f32|(0..8).fold(start,|acc,k|{
        let product=sample(p+64*k)*w[c+step*k];if negative{acc-product}else{acc+product}
    });
    out[0]=if path==0{dot(48,32,64,true,dot(16,0,64,false,dither as i32 as f32))}
        else{let v=dot(48,32,64,false,dot(16,0,64,true,0.0));if path==1{0.0-v}else{-v}};
    for i in 1..16{
        let x=16+i;let y=48-i;
        if path==0{
            out[i]=dot(y,32+i,64,true,dot(x,i,64,false,0.0));
            out[32-i]=0.0+dot(y,64-i,64,true,dot(x,32-i,64,true,0.0));
        }else{
            let mut acc=[0.0f32;4];
            for k in 0..8{let l=sample(x+64*k);let r=sample(y+64*k);
                acc[0]-=l*w[i+64*k];acc[1]-=r*w[64-i+64*k];
                acc[2]-=l*w[512+i+16*k];acc[3]-=r*w[656-i+16*k];}
            out[i]=acc[3]-acc[0];out[32-i]=acc[1]+acc[2];
        }
    }
    out[16]=dot(32,48,64,true,0.0);*produced=32;true
}
