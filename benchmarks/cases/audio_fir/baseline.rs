// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
use std::slice;
fn scalar(x:&[f32],c:&[f32],frac:u32)->f32{
    let (mut a,mut b)=(0.0f32,0.0f32);
    for (i,&sample) in x[..32].iter().enumerate(){a+=sample*c[i];b+=sample*c[i+32];}
    (f64::from(a)+(f64::from(b-a)*(1.0/113.0))*f64::from(frac)) as f32
}
fn fused(x:&[f32],c:&[f32],frac:u32)->f32{
    let (mut a,mut b)=([0.0f32;8],[0.0f32;8]);
    for (i,&s) in x[..32].iter().enumerate(){
        a[i%8]=s.mul_add(c[i],a[i%8]);b[i%8]=s.mul_add(c[i+32],b[i%8]);
    }
    let weight=(frac as f32)*(1.0f32/113.0);
    let mixed:[f32;4]=std::array::from_fn(|i|{let l=a[i]+a[i+4];let r=b[i]+b[i+4];(r-l).mul_add(weight,l)});
    (mixed[0]+mixed[2])+(mixed[1]+mixed[3])
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_fir(src:*const f32,n:usize,bank:*const f32,b:usize,dst:*mut f32,
    cap:usize,profile:u64,used:&mut u64,phase:&mut u64,fraction:&mut u64)->bool{
    if !matches!(profile,0|5)||n<640||b<384||cap<512{return false;}
    let x=unsafe{slice::from_raw_parts(src,n/4)};let c=unsafe{slice::from_raw_parts(bank,b/4)};
    let out=unsafe{slice::from_raw_parts_mut(dst,128)};
    let (mut pos,mut idx,mut frac)=(0,0,37u32);
    for value in out{
        let row=&c[32*idx..];*value=if profile==0{scalar(&x[pos..],row,frac)}else{fused(&x[pos..],row,frac)};
        frac+=2;idx+=2+usize::from(frac>=113);frac%=113;pos+=idx/2;idx%=2;
    }
    *used=pos as u64;*phase=idx as u64;*fraction=u64::from(frac);true
}
