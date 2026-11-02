// SPDX-License-Identifier: LGPL-2.1-or-later
// FFmpeg 8.1.1 Layer III short IMDCT.
unsafe fn read(p:*const u8,i:usize)->f32 {
    f32::from_bits(u32::from_le((p.add(i*4) as *const u32).read_unaligned()))
}
unsafe fn put(p:*mut u8,i:usize,x:f32) { (p.add(i*4) as *mut u32).write_unaligned(x.to_bits().to_le()); }
fn inverse(s:[f32;6])->[f32;12] {
    let a=s[0];
    let b=s[1]+s[0];
    let c=(s[2]+s[1])*f32::from_bits(0x3f5db3d7);
    let d=((s[3]+s[2])+b)*f32::from_bits(0x3fddb3d7);
    let e=s[4]+s[3];
    let f=(s[5]+s[4])+(s[3]+s[2]);
    let t=a-e;
    let u=(b-f)*f32::from_bits(0x3f3504f3);
    let base=a+e*0.5;
    let odd=f+b*2.0;
    let outer=(odd-d)*f32::from_bits(0x3f7746ea);
    let inner=(odd+d)*f32::from_bits(0x3e8483ee);
    let y0=(base-c)-outer; let y6=(base-c)+outer;
    let y2=(base+c)-inner; let y8=(base+c)+inner;
    [y0,t-u,y2,y2,t-u,y0,y6,t+u,y8,y8,t+u,y6]
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_mp3_short(src:*const u8,n:usize,old:*const u8,old_len:usize,win:*const u8,win_len:usize,
                    tmp:*mut u8,tmp_len:usize,pcm:*mut u8,pcm_len:usize,next:*mut u8,next_len:usize,written:*mut u64)->bool {
    if n<72 || old_len<276 || win_len<48 || tmp_len<144 || pcm_len<72 || next_len<72 {return false;}
    let spectra: [[f32;12];3]=std::array::from_fn(|band|inverse(std::array::from_fn(|i|read(src,band+3*i))));
    for (i,&sample) in spectra.iter().flatten().enumerate() {put(tmp,i,sample);}
    for i in 0..6 {
        let low=read(win,i); let high=read(win,i+6);
        put(pcm,i,read(old,4*i));
        put(pcm,i+6,spectra[0][i]*low+read(old,4*(i+6)));
        put(pcm,i+12,spectra[1][i]*low+spectra[0][i+6]*high);
        put(next,i,spectra[2][i]*low+spectra[1][i+6]*high);
        put(next,i+6,spectra[2][i+6]*high);
        put(next,i+12,0.);
    }
    *written=18;
    true
}
