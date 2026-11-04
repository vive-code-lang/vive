// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "byte_abi.hpp"
#include <algorithm>
#include <array>
#include <cstring>

namespace {
using Byte = std::uint8_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;
extern "C" const U32 vive_sha256_k[64];
extern "C" bool vive_sha256_native_blocks(Byte *, std::size_t, const Byte *, std::size_t);
constexpr U32 iv[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                       0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
U32 load(const Byte *p) {
    return (U32(p[0]) << 24) | (U32(p[1]) << 16) | (U32(p[2]) << 8) | p[3];
}
void store(Byte *p, U64 x, unsigned width) {
    while (width) { p[--width] = static_cast<Byte>(x); x >>= 8; }
}
U32 rotate(U32 x, unsigned n) { return (x >> n) | (x << (32 - n)); }
void blocks(Byte *ctx, const Byte *input, std::size_t n) {
    if (!n) return;
#ifdef VIVE_NATIVE_PROVIDERS
    if (vive_sha256_native_blocks(ctx, 104, input, n*64)) return;
#endif
    for (; n; --n, input += 64) {
        std::array<U32,64> w;
        std::array<U32,8> h;
        for (unsigned i = 0; i < 16; ++i) w[i] = load(input + 4*i);
        for (unsigned i = 16; i < 64; ++i) {
            auto a = w[i-15], b = w[i-2];
            w[i] = w[i-16] + (rotate(a,7) ^ rotate(a,18) ^ (a>>3)) + w[i-7]
                            + (rotate(b,17) ^ rotate(b,19) ^ (b>>10));
        }
        for (unsigned i = 0; i < 8; ++i) h[i] = load(ctx + 4*i);
        const auto initial = h;
        for (unsigned i = 0; i < 64; ++i) {
            const auto [a,b,c,d,e,f,g,last] = h;
            const U32 t1 = last + (rotate(e,6)^rotate(e,11)^rotate(e,25)) + ((e&f)^(~e&g)) + vive_sha256_k[i] + w[i];
            const U32 t2 = (rotate(a,2)^rotate(a,13)^rotate(a,22)) + ((a&b)^(a&c)^(b&c));
            h = {t1+t2,a,b,c,d+t1,e,f,g};
        }
        for (unsigned i = 0; i < 8; ++i) store(ctx + 4*i, h[i] + initial[i], 4);
        for (unsigned i = 0; i < 16; ++i) store(ctx + 40 + 4*i, w[48+i], 4);
    }
}
}

extern "C" bool cpp_db_block_sha256(const Byte *input, std::size_t n, Byte *ctx,
                                    std::size_t cap, Byte *digest, std::size_t size) {
    using namespace byte_abi;
    if (!valid(input,n) || !valid(ctx,cap) || !valid(digest,size) ||
        !disjoint(input,n,ctx,cap) || !disjoint(input,n,digest,size) ||
        !disjoint(ctx,cap,digest,size) || cap < 104) return false;
    for (unsigned i = 0; i < 8; ++i) store(ctx+4*i, iv[i], 4);
    store(ctx+32, 0, 8);
    if (n > UINT64_MAX / 8) return false;
    store(ctx+32, n, 8);
    blocks(ctx, input, n/64);
    const auto tail = n % 64;
    auto *pending = ctx + 40;
    if (tail) std::memcpy(pending, input + n - tail, tail);
    if (size < 32) return false;
    pending[tail] = 0x80;
    std::fill(pending + tail + 1, pending + 64, 0);
    if (tail >= 56) {
        blocks(ctx, pending, 1);
        std::fill(pending, pending + 56, 0);
    }
    store(pending + 56, U64(n) * 8, 8);
    blocks(ctx, pending, 1);
    std::memcpy(digest, ctx, 32);
    return true;
}
