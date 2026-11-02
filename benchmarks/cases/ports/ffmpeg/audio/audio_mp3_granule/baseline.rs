// SPDX-License-Identifier: LGPL-2.1-or-later
// FFmpeg 8.1.1 portable IMDCT36 factorization.
unsafe fn load(p:*const u8,i:usize)->f32 {
    f32::from_bits(u32::from_le((p.add(i*4) as *const u32).read_unaligned()))
}
unsafe fn store(p:*mut u8,i:usize,v:f32) { (p.add(i*4) as *mut u32).write_unaligned(v.to_bits().to_le()); }
fn cosine_nine(x:[f32;9])->[f32;9] {
    let sum=x[4]+x[8]-x[2]; let mid=x[0]+x[6]*0.5; let edge=x[0]-x[6];
    let a=(x[2]+x[4])*0.93969262078590838; let b=(x[4]-x[8])*(-0.17364817766693035);
    let c=(x[2]+x[8])*(-0.76604444311897803);
    let d=(x[1]+x[5])*0.98480775301220806; let e=(x[5]-x[7])*(-0.34202014332566873);
    let f=x[3]*0.86602540378443865; let g=(x[1]+x[7])*(-0.64278760968653933);
    [d+e+f,mid+a+b,(x[5]+x[7]-x[1])*(-0.86602540378443865),edge-sum*0.5,
     e-g-f,mid-a-c,d+g-f,mid+c-b,edge+sum]
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_mp3_granule(prefix:*mut u8,n:usize,old:*const u8,old_n:usize,wins:*const u8,win_n:usize,
    tmp:*mut u8,tmp_n:usize,pcm:*mut u8,pcm_n:usize,next:*mut u8,next_n:usize,active:*mut u64,longs:*mut u64)->bool {
    if n<2304 || old_n<2304 || win_n<1280 || tmp_n<144 || pcm_n<2304 || next_n<2304 {return false;}
    let data=std::slice::from_raw_parts_mut(prefix,2304);
    let limit=data.chunks_exact(72).rposition(|band| band.iter().any(|&b|b!=0)).map_or(2,|b|(b+1).max(2));
    let gains=[0.5019099187716737f32,0.5176380902050415,0.5516889594812459,0.6103872943807280,
               0.7071067811865475,0.8717233978105490,1.1831007915762493,1.9318516525781366,5.7368566228349276];
    for (band,input) in data.chunks_exact_mut(72).enumerate() {
        let offset=(band/4)*72+band%4;
        if band>=limit {
            for i in 0..18 { store(pcm,32*i+band,load(old,offset+4*i));store(next,offset+4*i,0.); }
            continue;
        }
        let mut x:[f32;18]=std::array::from_fn(|i|load(input.as_ptr(),i));
        for i in (1..18).rev() {x[i]+=x[i-1];}
        for i in (3..18).rev().step_by(2) {x[i]+=x[i-2];}
        for (i,&v) in x.iter().enumerate() {store(input.as_mut_ptr(),i,v);}
        let even=cosine_nine(std::array::from_fn(|i|x[2*i]));
        let odd=cosine_nine(std::array::from_fn(|i|x[2*i+1]));
        for i in 0..9 {store(tmp,2*i,even[i]);store(tmp,2*i+1,odd[i]);}
        let win=wins.add((band%2)*640);
        let output=|i:usize,cur:f32,tail:f32| {
            store(pcm,32*i+band,cur*load(win,i)+load(old,offset+4*i));
            store(next,offset+4*i,tail*load(win,20+i));
        };
        for j in 0..4 {
            let a=even[2*j+1]+even[2*j]; let b=(odd[2*j+1]+odd[2*j])*gains[j];
            for i in [9+j,8-j] {output(i,a-b,a+b);}
            let c=even[2*j+1]-even[2*j]; let d=(odd[2*j+1]-odd[2*j])*gains[8-j];
            for i in [17-j,j] {output(i,c-d,c+d);}
        }
        let c=odd[8]*gains[4];
        for i in [13,4] {output(i,even[8]-c,even[8]+c);}
    }
    *active=limit as u64;*longs=limit as u64;
    true
}
