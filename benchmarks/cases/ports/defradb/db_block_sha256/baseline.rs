// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod byte_abi;
use std::{ptr, slice};

extern "C" {
    static vive_sha256_k: [u32; 64];
    #[cfg(vive_native_providers)]
    fn vive_sha256_native_blocks(ctx: *mut u8, ctx_len: usize, input: *const u8, count: usize) -> bool;
}
const IV: [u32; 8] = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                      0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];

unsafe fn blocks(ctx: *mut u8, input: *const u8, count: usize) {
    if count == 0 { return }
    #[cfg(vive_native_providers)]
    if vive_sha256_native_blocks(ctx, 104, input, count * 64) { return }
    for block in 0..count {
        let mut w = [0u32;64];
        // Finish reading the block before publishing its schedule into the caller's scratch.
        for (i,word) in w[..16].iter_mut().enumerate() {
            *word = u32::from_be_bytes(*input.add(block*64 + 4*i).cast::<[u8;4]>());
        }
        for i in 16..64 {
            let a = w[i-15];
            let b = w[i-2];
            w[i] = w[i-16].wrapping_add(a.rotate_right(7)^a.rotate_right(18)^(a>>3))
                          .wrapping_add(w[i-7]).wrapping_add(b.rotate_right(17)^b.rotate_right(19)^(b>>10));
        }
        let mut h = [0u32;8];
        for (i,word) in h.iter_mut().enumerate() {
            *word = u32::from_be_bytes(*ctx.add(4*i).cast::<[u8;4]>());
        }
        let original = h;
        for i in 0..64 {
            let [a,b,c,d,e,f,g,last] = h;
            let t1 = last.wrapping_add(e.rotate_right(6)^e.rotate_right(11)^e.rotate_right(25))
                         .wrapping_add((e&f)^(!e&g)).wrapping_add(vive_sha256_k[i]).wrapping_add(w[i]);
            let t2 = (a.rotate_right(2)^a.rotate_right(13)^a.rotate_right(22)).wrapping_add((a&b)^(a&c)^(b&c));
            h = [t1.wrapping_add(t2),a,b,c,d.wrapping_add(t1),e,f,g];
        }
        for (i,word) in h.iter().enumerate() {
            *ctx.add(4*i).cast::<[u8;4]>() = word.wrapping_add(original[i]).to_be_bytes();
        }
        for (i,word) in w[48..].iter().enumerate() {
            *ctx.add(40+4*i).cast::<[u8;4]>() = word.to_be_bytes();
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn rust_db_block_sha256(input: *const u8, n: usize, ctx: *mut u8, cap: usize,
                                             digest: *mut u8, size: usize) -> bool {
    use byte_abi::{valid, disjoint};
    if !valid(input,n) || !valid(ctx,cap) || !valid(digest,size) || !disjoint(input,n,ctx,cap)
        || !disjoint(input,n,digest,size) || !disjoint(ctx,cap,digest,size) || cap < 104 { return false }
    for (i,word) in IV.iter().enumerate() {
        *ctx.add(4*i).cast::<[u8;4]>() = word.to_be_bytes();
    }
    *ctx.add(32).cast::<[u8;8]>() = [0;8];
    if n as u64 > u64::MAX / 8 { return false }
    *ctx.add(32).cast::<[u8;8]>() = (n as u64).to_be_bytes();
    blocks(ctx,input,n/64);
    let tail = n%64;
    let pending = ctx.add(40);
    if tail != 0 { ptr::copy_nonoverlapping(input.add(n-tail),pending,tail) }
    if size < 32 { return false }
    *pending.add(tail) = 0x80;
    slice::from_raw_parts_mut(pending.add(tail+1),63-tail).fill(0);
    if tail >= 56 {
        blocks(ctx,pending,1);
        slice::from_raw_parts_mut(pending,56).fill(0);
    }
    *pending.add(56).cast::<[u8;8]>() = ((n as u64)*8).to_be_bytes();
    blocks(ctx,pending,1);
    ptr::copy_nonoverlapping(ctx,digest,32);
    true
}
