// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#[cfg(vive_native_providers)]
extern "C" { fn vive_sha1_native_resident(ctx: *mut u8, len: usize) -> bool; }

fn compress(ctx: &mut [u8]) {
    #[cfg(vive_native_providers)]
    if unsafe { vive_sha1_native_resident(ctx.as_mut_ptr(),ctx.len()) } { return }
    let (chain,block)=ctx.split_at_mut(28);
    let state: [u32;5] = std::array::from_fn(|i|u32::from_be_bytes(chain[4*i..4*i+4].try_into().unwrap()));
    let mut words = [0u32;16];
    for (slot, bytes) in words.iter_mut().zip(block.chunks_exact(4)) {
        *slot = u32::from_be_bytes(bytes.try_into().unwrap());
    }
    let [mut a,mut b,mut c,mut d,mut e] = state;
    for i in 0usize..80 {
        if i>=16 {
            words[i%16]=(words[(i-3)%16]^words[(i-8)%16]^words[(i-14)%16]^words[i%16]).rotate_left(1);
        }
        let (mix,constant) = match i {
            0..=19 => ((b & c) | (!b & d), 0x5a827999),
            20..=39 => (b ^ c ^ d, 0x6ed9eba1),
            40..=59 => ((b & c) | (b & d) | (c & d), 0x8f1bbcdc),
            _ => (b ^ c ^ d, 0xca62c1d6),
        };
        let next = a.rotate_left(5).wrapping_add(mix).wrapping_add(e)
                    .wrapping_add(constant).wrapping_add(words[i%16]);
        (a,b,c,d,e) = (next,a,b.rotate_left(30),c,d);
    }
    for (i,(value,add)) in state.into_iter().zip([a,b,c,d,e]).enumerate() {
        chain[4*i..4*i+4].copy_from_slice(&value.wrapping_add(add).to_be_bytes());
    }
    for (dst,word) in block.chunks_exact_mut(4).zip(words) { dst.copy_from_slice(&word.to_be_bytes()); }
}

fn update(ctx: &mut [u8], used: &mut usize, mut input: &[u8]) {
    while !input.is_empty() {
        let copied=(64-*used).min(input.len());
        ctx[28+*used..28+*used+copied].copy_from_slice(&input[..copied]);
        *used+=copied;
        input=&input[copied..];
        if *used==64 { compress(ctx); *used=0; }
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_stored_docid_v5(ns: *const u8, ns_len: usize, name: *const u8, name_len: usize,
    context: *mut u8, context_len: usize, digest: *mut u8, digest_len: usize) -> bool {
    if ns_len!=16 || context_len<92 || digest_len<20 { return false; }
    let ctx=std::slice::from_raw_parts_mut(context,92);
    let state: [u32;5]=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];
    for (dst,word) in ctx[..20].chunks_exact_mut(4).zip(state) { dst.copy_from_slice(&word.to_be_bytes()); }
    let mut used=0;
    update(ctx,&mut used,std::slice::from_raw_parts(ns,ns_len));
    update(ctx,&mut used,std::slice::from_raw_parts(name,name_len));
    let length=(ns_len+name_len) as u64;
    ctx[28+used]=0x80;
    used+=1;
    if used>56 {
        ctx[28+used..].fill(0);
        compress(ctx);
        used=0;
    }
    ctx[28+used..84].fill(0);
    ctx[84..92].copy_from_slice(&(length*8).to_be_bytes());
    compress(ctx);
    ctx[20..28].copy_from_slice(&length.to_be_bytes());
    let output=std::slice::from_raw_parts_mut(digest,20);
    output.copy_from_slice(&ctx[..20]);
    output[6]=(output[6]&15)|80;
    output[8]=(output[8]&63)|128;
    true
}
