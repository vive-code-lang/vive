// SPDX-License-Identifier: LGPL-2.1-or-later
// FFmpeg 8.1.1 portable DCT32 butterfly factorization.
const GAINS: [f32;31] = [f32::from_bits(0x3f002785),f32::from_bits(0x3f01668b),f32::from_bits(0x3f03f45b),f32::from_bits(0x3f07f268),f32::from_bits(0x3f0d9838),f32::from_bits(0x3f153b3a),f32::from_bits(0x3f1f5c6e),f32::from_bits(0x3f2cc03d),f32::from_bits(0x3f3e99ee),f32::from_bits(0x3f56df9e),f32::from_bits(0x3f78fa3b),f32::from_bits(0x3f95b035),f32::from_bits(0x3fbdf91b),f32::from_bits(0x4003b2af),f32::from_bits(0x405a1642),f32::from_bits(0x41230a46),f32::from_bits(0x3f009e8d),f32::from_bits(0x3f05c278),f32::from_bits(0x3f11233f),f32::from_bits(0x3f25961d),f32::from_bits(0x3f49c480),f32::from_bits(0x3f87c449),f32::from_bits(0x3fdc7926),f32::from_bits(0x40a33c9c),f32::from_bits(0x3f0281f7),f32::from_bits(0x3f19f1bd),f32::from_bits(0x3f6664d7),f32::from_bits(0x402406cf),f32::from_bits(0x3f0a8bd4),f32::from_bits(0x3fa73d75),f32::from_bits(0x3f3504f3)];
fn stage<const WIDTH: usize>(x: &mut [f32;32]) {
    for (index, group) in x.chunks_exact_mut(WIDTH).enumerate() {
        let (left,right)=group.split_at_mut(WIDTH/2);
        for (i,(a,b)) in left.iter_mut().zip(right.iter_mut().rev()).enumerate() {
            let coefficient=GAINS[32-WIDTH+i];
            let difference=*a-*b;
            *a+=*b;
            *b=if index%2==0 { coefficient*difference } else { -coefficient*difference };
        }
    }
}
#[no_mangle]
pub unsafe extern "C" fn rust_audio_mp3_dct(band:*const u8,n:usize,out:*mut u8,cap:usize,written:*mut u64)->bool {
    if n<128 || cap<128 { return false; }
    let mut x=std::array::from_fn(|i| f32::from_bits(u32::from_le((band.add(i*4) as *const u32).read_unaligned())));
    stage::<32>(&mut x); stage::<16>(&mut x); stage::<8>(&mut x); stage::<4>(&mut x); stage::<2>(&mut x);
    for (group,quartet) in x.chunks_exact_mut(4).enumerate() {
        quartet[2]+=quartet[3];
        if group%2==1 {
            quartet[0]+=quartet[2]; quartet[2]+=quartet[1]; quartet[1]+=quartet[3];
        }
    }
    for offset in [8,24] {
        for pair in [0,4,2,6,1,5,3,7].windows(2) { x[offset+pair[0]]+=x[offset+pair[1]]; }
    }
    let rhs=[24,25,26,27,28,29,30,31,20,21,22,23,18,19,17];
    for i in 0..16_usize {
        let pos=(i as u8).reverse_bits() as usize >> 3;
        (out.add(4*pos) as *mut u32).write_unaligned(x[i].to_bits().to_le());
        let odd=if i<15 { x[i+16]+x[rhs[i]] } else { x[31] };
        (out.add(4*(pos+1)) as *mut u32).write_unaligned(odd.to_bits().to_le());
    }
    *written=32;
    true
}
